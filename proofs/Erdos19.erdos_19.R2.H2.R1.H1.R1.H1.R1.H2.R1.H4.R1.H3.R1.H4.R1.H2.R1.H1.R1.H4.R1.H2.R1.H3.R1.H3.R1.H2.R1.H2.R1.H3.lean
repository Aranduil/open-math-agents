import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1

open private State State.mk State.m State.rYes State.rNo State.uYes State.uNo State.rdLo State.rdHi
  State.aMask State.aNo State.aNbr State.aForb State.acCnt State.cap8 State.aEdges
  PackedStream checkStream unpackChunk unpackStream runStep runBranchAW runBranchE
  getAEdge addAEdge setRdLo setRdHi setRNoSameW setANoSameC or12
  runMatchRemAC runMatchRemAW runMatchRemA runBranchTY runBranchTX runBranchTC
  checkOrbits mkBase orbits4Lo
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

private def s0 : State := State.mk 4 58042609901685992013648122 11168071437177082342628936065100911924522757 8149370752269519 2818864 88681910 58900012470 4503599627371520 0 158456325028528675187088949248 0 16777224 0 [(1, 8, 4)]
private def w0 : List Nat := [
  0x148c0048c0108c0008c00a700006c000000046c0106c0006c000000146c0046c0106c0006c008700004c000720003200006000000144c0044c0104c0004c000320000600a3000006000510023000006,
  0x300006000060000450008c000600008c0150b00006000000048c0108c0008c000000148c0048c0108c0008c00a7000007000060006c000600004500007000060008c000000048c0108c0008c00000,
  0x146480015100006001510186c0108400e0a00c0a00a0a0080a000070000601c6c0186c0000001c6c0186c00210000200444c0108a00007000060011600006001110106a0011100006000510003200006,
  0x600000000250088c000250088c0000001c8c0088c0000001c8c00c8c0188c0088c00610000250088c000250088c0108400e0a00c0a00a0a0080a00007000060088c000000088c0041001c6c0146a,
  0x88c0000001c8c0088c0000001c8c00c8c0188c0088c00610000450088c000450088c000200444c014aa010ab0108a00a0a00007000060088c000000088c004100186c000060108400007000060186c,
  0x1c8c00c8c0188c0088c00610000250088c000250088c010840146a00e0a00c0a00a0a0080a00007000060088c000000088c0041001c6c0146a001400000600140001400000600000000450088c00045,
  0x444c0108a00007000060086c000000086c0041000140000060014000140000060002500006018750186c000060108400007000060186c0000600000000250088c000250088c0000001c8c0088c00000,
  0x172a0152a012ea012ca012aa0108a00006008ac0130b0108a00007000060002001cac008ac0002000cac018ac008ac006500088c0000001c8c0088c0000001c8c00c8c0188c0088c006100086c00020,
  0x40008cc0126b00052000120000700006000400004500000038ac0384c0130b012eb010eb0108a0126b0000700006018cc0025000012000060001000001008ac00020008ac00895008750086c0444c,
  0x108a0146b0000700006000200444c0130b0108a0146b0000700006008ac00045008ac004500088c0000001c8c0088c0000001c8c00c8c0188c0088c006100086c000000000000040000520001200006,
  0x6000100088c0004000001008ac00045008ac0002001cac008ac0002000cac018ac008ac0065000001008ac00020008ac008950088c008750444c0172a0152a012ea012ca012aa0108a000060130b,
  0x60006c000000046c0106c0006c000000146c0046c0106c0006c00a700000c0000600000000000000000040000450000100006008cc00045008cc0045000052000120000600013000070000600013,
  0x150a0130a010ea00e0a00c0a00a0a0080a000070000601c8c0188c010e400007000060188c000000188c002500006c000000046c0106c0006c000000146c0046c0106c0006c0087001304010ea00007,
  0x88c0000000025008ac010e400e6b0000700006008ac0130a010e400e6b0000700006008ac0041000025018ac000020000601cac018ac002100088c000000088c00450000450188c000740444c0170a,
  0x6015240126b00006000750150a0130a0000700006015240126b00006000750150a0130a0000700006001100006c00040000450088c01304010ea00007000060088c0130a01304010ea0000700006,
  0x188c015040130a010ea00e0a00c0a00a0a0080a000070000601c8c0188c015040130a010ea00e0a00c0a00a0a0080a000070000601c8c0188c00310015240126b00006000750150a0130a0080a00007,
  0x60001000002000c8c0188c0002000c8c0188c0000000c8c0188c00710015040130a010ea00152000070000600c8c000020000600c8c000020000600c8c00510015040130a010ea0148b0000700006,
  0x304c010ca0108a00a0a000070000600c6a0000600071000060002002c4c0284c010aa0108a00007000060011100a6a00006000200244c0204c0108a00007000060086a0000600071000060010000100,
  0x10000601cac018ac002500088c000000088c004100000101c8c0188c00001000060188c000000188c002100006c0166a0146a00006000000146c0046c0106c0006c0087000e6a00006000200344c,
  0xe0a00a0a00007000060088c000400000100006008ac0108400e0a00a0a0000700006008ac0108400a0a0000700006008ac004500000101cac018ac00080018ac010ca0108a00e0a00a0a0000700006,
  0x202c0100c0001500006010ca0108a00e0a00a0a00007000060006c000000146c0046c0106c0006c00a70000250006c01c2c0166a0126a000060000000001000060088c0012000006010ca012ab0108a,
  0x18ac010ca0108a00e0a00a0a0000700006000010000601cac018ac002500088c000000088c004100000101c8c0188c00001000060188c000000188c002100006c0166a0146a00006000200006c0284c,
  0x60088c0012000006010ca012ab0108a00e0a00a0a00007000060088c000400000100006008ac0108400e0a00a0a0000700006008ac0108400a0a0000700006008ac004500000101cac018ac00080,
  0x80a00007000060006c000000046c0106c0006c000000146c0046c0106c0006c00a70000000046c0106c0006c000000146c0046c0106c0006c0087001c2c0166a0146a0126a00006000600000000001,
  0x130a010ea00cab0108a00c0a00a0a00007000060006c000000046c0106c0006c000000146c0046c0106c0006c00a7000c6a00006000710000c0000600060000600108400c8b00a8b00e0a00c0a00a0a,
  0x60108400c0a00a0a00007000060088c000000088c0041000001000060188c01304010ea012cb012ab00cab0108a00c0a00a0a00007000060000001c8c0188c002100006c00014000060170a0150a,
  0x250088c000000088c00410000010188c00001000060188c0000001c8c0188c002100006c000000046c0106c0006c000000146c0046c0106c0006c0087000000000010088c0108400c0a00a0a00007,
  0x88c000000088c00410000010188c000450188c00001000060188c0000001c8c0188c002100006c00000000250088c00120000060130a010ea012cb012ab00cab0108a00c0a00a0a00007000060088c,
  0x106c0006c0087000e6a000060006000000000010088c00140000060088c000750150a010ea014cb014ab00cab0108a00c0a00a0a001520000700006000010088c0108400c0a00a0a001520000700006,
  0x60006c000000146c0046c0106c0006c000000146c0046c0106c0006c00a70000010006c01c2c0166a0126a00006000010006c0166a0146a00006000000146c0046c0106c0006c000000146c0046c,
  0x146c0046c0106c0006c0087001c2c0166a0146a0126a00e6a000060010000100000600002501c2c0166a0146a0126a0000600060000010006c0166a0146a00006010e400eab0108a00e0a00a0a00007,
  0x1000010000100000060006000060000600108400e0a00c0a00a0a0080a00007000060006c000000146c0046c0106c0006c000000146c0046c0106c0006c00a70000000146c0046c0106c0006c00000,
  0x7000060168a0086a0000600071000060017100006001710006c000000146c0006c000000146c0006c000000046c0106c0006c000000146c0046c0106c0006c008700144a00006000510124a00006,
  0x106b00a0a0080a000070000601cac018ac002500088c000000088c00410000450188c000250188c01074000750170b016aa0168a00c0a00007000060188c0000001c8c0188c0021000c6a0000601684,
  0xcac008ac0045000045018ac01074000750170b016aa0168a00c0a000070000601074000750384c0170b016eb010eb016aa010ab0168a0108b0106b00c0a0000700006018ac016840108b00c8b00a8b,
  0x250088c0004001074000750170b016aa010ab0168a0108b0106b00c0a0017200007000060002500cac008ac000740344c0304c0170b016cb010cb016aa010ab0168a0108b0106b0124a0000700006,
  0x146c0046c0106c0006c00a7000160000060016000160000060016000006001600004500006000060006000060000600000000001000060202c00006016aa0168a00c0a001720000700006000250088c,
  0x6001600100c000150166a0146a00e6a14648000060202c000060108a000060011100c6a00006000200244c0204c000060108b0086a000060007100007000060006c000000046c0106c0006c00000,
  0x2001c6c0444c0011100007000060186c000200304c00007000060186c0000001c6c0186c002500164a0144a0000600060000000146c0006c0006000060000600010000100001000010000006010c4,
  0xc8c0088c004500086c0002000c6c0186c0086c0000001c6c00c6c0186c0086c006500010000100000010000600015000060186c0000c0170a0150a0130a010ea010ca00006000800186c0108a00006,
  0x7000060061000025018cc00080018cc0130b0108a0126b00e0a00c0a00007000060021000006001110005200006000500088c000400005300006000530000600053000060005000c8c0088c00000,
  0x128a000060130b0128a00007000060188c0021000006001310086c00040000400005300006001000010001304010ea010ca00e0a00c0a00007000060086c000060000000025008cc0108400e0a00c0a,
  0x86c0000600000000450088c0000000045008ac000140170a0150a010ea010ca010aa000060130b0128a0108b000070000600000008ac004100088c00610000450188c000200208c0242c0202c00006,
  0x700006001310106a0011100a6a00006000710086a000060007100006000510006c000000046c0106c0006c000000146c0046c0106c0006c008700007200032000060004000120001200004500006,
  0xe0a00c0a00a0a0080a000070000601c8c0188c0000001c8c0188c00210000060006c0000600020000750444c0204c0000c0172a0170a0150a010ea010ca000060204c0130b010ab0128a0106a00a0a,
  0x88c0130a01304012ea012ca010ab0108b00a8b00a0a0080a00007000060088c000000088c00410000010188c000010188c001600000601895000750152a0130a010cb010ab00cab0108b00c8b00a8b,
  0x204c0442c0130a000060204c0108a00a0a0000700006001200012000120001200000600000000010088c00140000060088c0146a0007201304012ea012ca010ab0108b00a8b00a0a0080a0000700006,
  0x10ea012cb010ca012ab0128b00a8b00a0a0080a00007000060088c00072000000088c00410000010188c000010188c00001000060188c0000001c8c0188c00210000060000c0000600120000060006c,
  0x10000100001000000600000000250088c001400088c0146a0007200120000060088c00075000150150a0130a010ea010ca012ab0128b00a8b00a0a0080a00007000060088c000140170a0150a0130a,
  0x41000001018cc001400000601ccc018cc000a0000060408c0108b0146a00e0a00c0a00a0a0080a000070000601ccc018cc00000018cc002100000600cac00072000700146a0106a00e6a0000600100,
  0x8cc0000100006008cc0106c000750130b0128b0108b0146a0106a00e0a00c0a00a0a0080a0000700006008cc000a0000060408c0108b0146a00e0a00c0a00a0a0080a0000700006008cc00000008cc,
  0x10ab0108b00a8b00a0a0080a00007000060088c000000088c004100106a0011100a6a00006000710086a00006000710164a0144a000060006000060000600006000060000600000000001008cc00140,
  0x1c8c0188c00210000450088c00140000060088c0146a146480007200120000060130b012ab010ab0128b0108b00a8b0106a00a0a0080a00007000060088c01074000750204c0152a0130a00006,
  0x1008ac00025008ac0000001cac008ac0000001cac00cac018ac008ac006100188c01074000750204c0152a0130a00006010ab0108b00a8b00e0a00c0a00a0a0080a000070000601c8c0188c,
  0x204c000060108b00c0a00a0a0080a0000700006018ac0000001cac018ac002100007000c6a0000600100001000010000045000060000600001000060204c0108a00a0a000070000600000000450188c,
  0x208c0204c000060128b00c0a00a0a0080a0000700006008ac000a0000060408c0108b00c0a00a0a0080a0000700006008ac0106a0007200000008ac0041000025018ac00025018ac00001000060208c,
  0x8cc0041000001001400000601ccc018cc000010000601ccc018cc0000001ccc018cc002100000600cac0146a0106a1464800072000060000000025008ac00140008ac0146a14648000720012000006,
  0x1c8c0188c0000001c8c0188c002500146a0106a00e6a00c6a1464800006000600006000060000010000600cac0146a00e6a146480007200006000000000100140008cc000010000100006008cc00000,
  0x8ac0061000001008ac00140008ac0000601074000750130b00006004100144a00e0a00c0a00007000060088c000010000600c8c0088c0000000c8c0088c00450000010000601c8c0188c0000100006,
  0x510006c0004000060000600004001074000750130b0106a0144a00e0a00c0a00007000060088c0000000001008ac0000001cac008ac0107400075000060000001cac008ac0000001cac00cac018ac,
  0x450188c000200204c000060080a00007000060188c000200204c000060108b0080a00007000060188c00140000060384c00e8b0080a00007000060188c000000188c002500086a000060007100006,
  0x41000045018ac000200204c00072000060108b0080a0000700006018ac000200204c000060108b0080a000720000700006002100088c0002000c8c0188c0088c0000001c8c00c8c0188c0088c00650,
  0x88c000200204c000060080a00007000060088c000450088c0000000045008ac00000008ac0108b0080a000070000600045008ac00020020cc008ac0204c000060080a00007000060007200000008ac,
  0x6010ab00a0a00007000060188c0000001c8c0188c0021000a6a0000600140000060244c0204c0148a00007000060086a000060007100006001510164a0124a000060006000060000600004000045,
  0x60088c0000101c2c0126a00e6a00c6a12648000060088c0000001c8c00c8c0188c0088c00610000250188c000200244c0284c0204c000720000600a8b00a0a0080a00007000060188c000200284c,
  0x400014000140000060014000045000060000600060000600000101c2c0126a0106a00e6a00c6a126480000600000000250088c000200284c0000600a0a00007000060088c000010106a00e6a00c6a,
  0x3200006000000144c0044c0104c0004c000320000600a30000000144c0004c000000144c0004c000000044c0104c0004c000000144c0044c0104c0004c008700164a0144a0124a000060002000060,
  0x60007100a6a00006000200244c0204c000060108b0086a000060007100007000060006c000000046c0106c0006c000000146c0046c0106c0006c00a70000320000600030000000144c0004c00072,
  0x730008000c8c0088c0008000c8c0088c000600088c00006004900101400015000060408c001200408c00006000e00408c00006000a00408c0000600090000060202c000060108a000060011100c6a,
  0x140166a0146a0126a1664814648126480000600100001000010000006010a4000060008000001000060088c001200088c000800000600c8c0088c0002001c8c00c8c0088c0069000001000060088c,
  0x86a00006000710000600051000060005100006000510003200006000300002c000000142c0042c0102c0002c00a3000040000200006000072000320000600060000000146c0006c000600006000060,
  0x6c00a70001400014000025000060006c0002c00006000200244c0204c0148a0000700006001510006c000200244c0204c000060128b0080a00007000060006c000000146c0046c0106c0006c00870,
  0x126a0106a0000600060001400014000025000060006c0000c00006000200244c0204c0148a0000700006001510006c000200244c0204c000060108b0080a00007000060006c000000146c0046c0106c,
  0x86c004100002004c4c0130b0106a00e0a00c0a00a0a0080a000070000601c6c0186c000200444c0130b0126a00e0a00c0a00a0a0080a000070000601c6c0186c000000186c002100166a0146a,
  0x144a0000600060000600000000c9400c8c0188c0544c0152b0150b0130b0126a0106a0015200007000060086c0002004c4c0130b0106a00007000060086c000200444c0130b0126a00007000060086c,
  0x60006c0102c000350130b0166a0146a0106a00e6a1464800006000200244c0204c000060128b0086a000060007100007000060006c000000046c0106c0006c000000146c0046c0106c0006c00870,
  0x1464800006000200244c0204c000060108b0086a000060007100007000060006c000000046c0106c0006c000000146c0046c0106c0006c00a70000450006c000000146c0006c00060000600006000160,
  0x46c0106c0006c000000146c0046c0106c0006c008700164a0144a0000600060000450006c000000146c0006c00060000600006000160000060006c0100c000150130b0166a0146a0126a00e6a,
  0x6c000000146c0046c0106c0006c00a70000000146c0006c001000010000100000060002c0130a010ea010ca0000600045000060108a00006000200444c000060130b0106a0011100007000060006c,
  0x200002000033000060004000060000000146c0006c0010000100000140000c0170a0150a0130a010ea010ca0000600045000060108a000060011100007000060006c000000046c0106c
]
private def s1 : State := State.mk 4 649037126673837127584170465775866 11168071436528045273997708839202733472395013 224278172400942287 2818864 220806582 58902109622 4512395720393856 2048 158495010654756343320680071168 0 18874384 0 [(1, 8, 4), (1, 7, 1)]
private def w1 : List Nat := [
  0x444c0000700006001160186c000200484c0130b0106a00007000060186c000200444c00c0a00a0a0080a000070000601c6c0186c0000001c6c0186c002100106a001110000600051000320000600030,
  0x6018ac000200444c00a0a0080a000070000601cac018ac000200304c010cb0000700006018ac002500088c0000000c8c0188c0088c0000001c8c0088c0000001c8c00c8c0188c0088c0061000020,
  0x25008cc0002000ccc018cc008cc006500004500025008cc000200444c0170b0000700006008cc00025008cc00045008cc0000000cec018ec008cc00112000120000600450000200484c0130b00007,
  0xcac008ac001120005200012000060002001ccc008cc008ac0005200012000060000000ccc018cc00cac008ac001120001200006004100004000045008cc0002000ccc018cc008cc0002001ccc008cc,
  0x7000060004000040000450000600025008ec0000600045008ec0000600450008cc0002000ccc018cc008cc0002001ccc008cc00045008cc0002000ccc018cc008cc0065000012000060001000040,
  0x304c0130b012cb010cb0126b0122a00e0a0000700006018ac0025000c8c0088c000200444c00007000060088c0000000c8c0088c0041000000000400005200012000060002001ccc008cc0005200012,
  0x6008cc000060002000ccc018cc008cc0065000012000060001000025018ac000200484c0130b00e0a0000700006000200444c0130b0126b0122a00e0a00a0a0080a000070000601cac018ac00020,
  0x8ec00006015040130b0126b0122a00e0a001120000700006008ec0000600025008ec0000600025008ec0000600450008cc0002000ccc018cc008cc00000038ac0130b012eb010eb0126b0122a00007,
  0x4ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00a700088c000000004000052000120000600040008cc0126b0122a00e0a00052000120000700006000400004000001,
  0x601ccc018cc000200304c0150b014cb010cb0166b0000700006018cc00250000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0087000025000ac,
  0x600025008cc000200444c0150b0166b0000700006008cc00025008cc00045008cc0045000045000200484c0152b0150b0130b0166b0000700006018cc000200444c0150b0166b00a0a0080a00007,
  0x8950088c0444c0172a016ea016ca016aa0168a000060170b001720000700006000ac00040008d4008cc000ac018750186c0444c0152a014ea014ca014aa0148a00152000060150b0166b0015200007,
  0x18ac008ac0065000c8c0088c000200444c00007000060088c0000000c8c0088c004100086c0000000c6c0186c0086c0000001c6c0086c0000001c6c00c6c0186c0086c00610000000006000020000ac,
  0x6018cc0025000012000060001000025008ac0002000cac018ac008ac0002001cac008ac000200444c0484c000060152b0130b012eb010eb0126b0106a0122a0000700006008ac000060002000cac,
  0xe0a001120000700006008ec0000600025008ec0000600025008ec0000600450000200484c0130b0106a00e0a000070000600000030ac0304c0152b0130b012cb010cb0126b0106a0122a00e0a00007,
  0xac00000014ac004ac010ac000ac00a700088c000000004000052000120000600040008cc0152b0126b0122a00e0a00052000120000700006000400004000001008ec00006015040130b0126b0122a,
  0x8cc00025008cc00045008cc00450000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0087000025000ac00000004ac010ac000ac00000004ac010ac,
  0x18cc008cc0002001ccc008cc00025008cc0002000ccc018cc008cc00650008d4008cc000ac008750086c0150b014ea0166b0106a00152000070000600025008cc000200444c0150b0166b0000700006,
  0x60186c0000001c6c0186c002100000600000000000006000020000ac008950088c0444c0172a016ea016ca016aa0168a000060170b0106a001720000700006000ac0004000045008cc0002000ccc,
  0x60008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00a70001510186c000200484c0108a00007000060186c010840080a00007,
  0x700006018ac010840122a0080a0000700006018ac000200304c012cb0108a0122a0000700006018ac002500008c0000100006010ab0166a0126a00c6a00a6a000060206c0202c000060108a00007,
  0x8cc0002000ccc018cc008cc00025008cc0002000ccc018cc008cc0000001ccc00ccc018cc008cc00650008ac00025008ac0004500cac008ac0000000cac008ac0045000025018ac000200484c0108a,
  0x108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c008700004000025008ac000200484c0152b0108a0146b0144a000070000600cac008ac0004000025,
  0x8ac0000000cac008ac0045000025018ac000200484c0108a0000700006018ac010840122a0080a0000700006018ac000200304c0130b012cb0108a0122a0000700006018ac002500008c000000048c,
  0x152b0108a0146b0144a000070000600cac008ac0004000025008cc0002000ccc018cc008cc00025008cc0002000ccc018cc008cc0000001ccc00ccc018cc008cc00650008ac00025008ac0004500cac,
  0x14cb0148b0108a00c8b0146a00a0a0080a00007000060188c0025001c6c0146a00060000450124a124280000600045000060004500006000510008c000000148c0008c0004000025008ac000200484c,
  0x1c8c00c8c0188c0088c00650000250188c00020018750484c0152b0148b0128b0108a0146a00c0a00a0a0080a00007000060188c010840146a00c0a00a0a0080a00007000060188c000200304c,
  0x8ac00000008ac004500088c0000000001008ac0000000cac018ac008ac00045008ac0061000001008ac000010000600cac008ac00045008ac0000000cac008ac004100088c0002000c8c0188c0088c,
  0x600040000250088c0002001c8c0088c0002000c8c0188c0088c0004000025008ac0108400c0a00a0a0080a00152000070000600025008ac00145008ac0108400c8b0146a00a0a0080a0000700006,
  0x87000c8c0088c0000000c8c0088c004100086c0000001c6c00c6c0186c0086c006100014000006001400014000006001400000600145000060186c00006000200204c0148a0108a00007000060186c,
  0xac00000014ac004ac010ac000ac00a7000045000ac0108400e0a0000700006000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac,
  0x600108400e0a0000700006000ac000200484c0482c0202c000060130b0128b0108a0126b0122a00e0a0000700006000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac,
  0x6010840146b0005200012000070000600045000120000600010000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac008700088c,
  0x6000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00a7000045000ac01084001520000700006000ac00000000450005200012,
  0x86c00000000600000000045000520001200006010840146b0005200012000070000600045000120000600010000ac0000100006010ab0166a0126a00c6a00a6a000060202c000060108a0146b00007,
  0x6000000048c0108c0008c01c2c0166a0126a00e6a0e60800006000000148c0048c0108c0008c00a7000a6a00006000200244c0204c0108a00007000060086a00006000710086c0000000c6c0186c,
  0x108c0008c00870000010008c01c2c0166a00e6a00c6a0e608000060002002c4c0284c0202c0150a014ea014ca00006010ab0108a00a0a00007000060008c000000048c0108c0008c0166a0126a00c6a,
  0x6001510008c000010008c01c2c0166a00e6a00c6a0e60800006000000048c0108c0008c0166a0126a00c6a00006000000048c0108c0008c01c2c0166a0126a00e6a0e60800006000000148c0048c,
  0xa0a0000700006000e0000060008c008750202c0150b014ab010ab0148a0108a00e0a00a0a000070000600140000060202c0150b014ab010ab0148a0108a00c0a00a0a0000700006000020000600090,
  0x6014840108a00c0a00a0a0000700006014840108a00a0a00007000060029000140000060202c0150b014ab010ab0148a0108a00a0a000070000600140000060202c0150b014ab010ab0148a0108a,
  0xc6a0e60800006008ac000010166a0126a00c6a00006008ac000010000601c2c0166a0126a00e6a0e60800006008ac0002001cac008ac00690014840108a00a0a0000700006014840108a00a0a00007,
  0x45000ac00045000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00890000010000601c2c0126a00e6a00c6a0e60800006008ac000010000601c2c0166a00e6a,
  0xe6a00c6a0e6080000600140000060014000140000060014000006014a40108a00007000060008000045000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00a90,
  0x108400e0a00c0a00a0a0080a00007000060108400c8b00e0a00a0a0080a0000700006018ac002500088c000000088c0041001c2c0166a0126a00e6a00c6a0e6080000600060000010008c01c2c0126a,
  0x1000060088c00001000060088c000400000100006008ac000250000100006008ac0000100006008ac0108400c8b00e0a00a0a0080a0000700006008ac0045000001018ac000250000100006018ac,
  0x10ea010ca0122a0080a00007000060006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c00a700086a0000600071000060000c000060000000060000600006000000,
  0x188c002100006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c0087001304010ea010ca0128b0080a00007000060006c000200244c0204c000060170a0150a0130a,
  0x600c8c0088c000450088c0000000c8c0088c00410000250130a0188c01304010ea010ca0128b0080a00007000060188c01304010ea010ca0128b00c0a0080a00007000060188c0130a0000001c8c,
  0x128b0080a00007000060188c015040130a010ea010ca0148b0122a00c0a0080a00007000060188c0000001c8c0188c002100006c00000000450088c000200484c0130a010ca0128b00e0a0080a00007,
  0x10ca0148b0080a0015200007000060002500c8c0088c015040130a010ea010ca0148b00e0a0080a0015200007000060088c0000000c8c0088c00410000250188c000450188c01304010ea010ca0148b,
  0x1c2c0166a0146a00e6a0e60800006000000046c0106c0006c0166a0146a0126a00006000000146c0046c0106c0006c0087000c6a000060006000000000250088c000e0000060088c000750150a0130a,
  0xe60800006010c40122a00c0a00007000060006c000000046c0106c0006c0166a0146a0126a00006000000146c0046c0106c0006c00a70000010006c01c2c0166a0126a00e6a0e60800006000010006c,
  0x6c008700144a00006000510124a124280000600051000060010000100001000000600060000600002501c2c0166a0146a0126a00e6a0e608000060006000001000060006c01c2c0166a0146a00e6a,
  0x17100a6a000060168400007000060168a0086a000060007100006001710006c000000146c0006c000000146c0006c000000146c0046c0106c0006c000000046c0106c0006c000000146c0046c0106c,
  0x168a0106a00e0a000070000601074000750170b0168a0106a00c0a000070000601074000750170b0168a0106a0080a000070000601074000750170b0168a0106a0000700006000b00106a0011100006,
  0x60188c016840108b00a8b0106a0122a0080a000070000601c8c0188c002b001074000750170b0168a0106a000070000601074000750170b0168a0106a0122a00007000060000200006000740170b,
  0x188c0088c006b0000250188c016a4010ab0168a0106a00a0a00007000060188c016a40168a0106a000070000601c8c016a4010ab0168a0106a00a0a00007000060188c016840108b0106a00a0a00007,
  0x48c0008c000a00048c0008c000000148c0048c0008c008b0000250088c0002000c8c0188c0088c0002001c8c0088c000250088c0002000c8c0188c0088c0002000c8c0188c0088c0002001c8c00c8c,
  0x160000060016000160000060004500006000060010000100001000010000006000250000600006016a4010aa0168a00007000060004500006000a0000000148c0008c000000148c0008c000000148c,
  0x106c0006c000000046c0106c0006c000000146c0046c0106c0006c00a7000160000060016000160000060004500006000060006000060000600000101c2c0146a0126a0106a00e6a146480e60800006,
  0xe00408c00006000c00408c0000601014000150000600090000060202c000060108a000060011100a6a00006000200244c0204c000060108b0086a000060007100007000060006c000000146c0046c,
  0x60100c000150150b0146b000060088c0008000c8c0088c000730008000c8c0088c0008000c8c0088c000600088c0000600490000450408c00001000060100c00015000060408c001200408c00006,
  0x150a0130a010ea010ca00006010a4000060008000001000060088c00073000060088c000800000600c8c0088c000e00088c000800000600c8c0088c0002001c8c00c8c0088c00690000250088c00001,
  0x2500164a0144a0000600060000000146c0006c000600006000060001600000601c2c0100c000150166a0146a0126a00e6a146480e60800006001000010000100001000000600045000060000c0170a,
  0x650000200484c0482c0130b0126b0000600c8c0088c000200284c0282c010ab00a6b0000600c8c0088c0000000c8c0088c0045000007000060186c000200284c00007000060186c0000001c6c0186c,
  0x88c004500086c0002000c6c0186c0086c0000001c6c00c6c0186c0086c00650000200484c00007000060186c000400002000c8c0188c0088c0002000c8c0188c0088c0000001c8c00c8c0188c0088c,
  0x4ac010ac000ac00a7000000014ac000ac00045000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0087000c8c0088c0000000c8c,
  0x60021000c8c0088c0006000045000ac000200284c0282c00006010ab00a6b00e0a0000700006000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac,
  0x6000400002000c6c0186c0086c000400000000045008ac0000000cac018ac008ac0061000045018ac000200484c0130b00e0a0000700006000200484c0482c000060130b0126b0122a00e0a00007,
  0x106c0006c000000146c0046c0106c0006c00a70000000146c0006c000000146c0006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c008700164a0144a0124a12428,
  0xc00408c00006000a00408c0000600090000060202c000060108a000060011100a6a00006000200244c0204c000060108b0086a000060007100007000060006c000000046c0106c0006c000000046c,
  0x88c0069001014000150150b0146b000060088c0008000c8c0088c000730008000c8c0088c0008000c8c0088c000600088c00006004900101400015000060408c001200408c00006000e00408c00006,
  0x60010000100001000000600045000060170a0150a0130a010ea010ca00006010a4000060008000001000060088c000800000600c8c0088c000e00088c000800000600c8c0088c0002001c8c00c8c,
  0x46c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c008700007200032000060004000060000000146c0006c0006000060000140166a0146a0126a00e6a16648146480e608,
  0x4100106a0011100a6a00006000710000600051000200006c04c4c0204c0172a0152a012ea012ca012aa0144b000060484c0130b0128b0080a0000700006001360086a000060007100006000510006c,
  0xa0a0080a000070000600c8c0088c000200088c000750444c0484c0204c0000c0152a0170a010ea010ca000060130b012ab010ab0128b0108b00a8b00a0a0080a00007000060088c0000000c8c0088c,
  0x601cac018ac00000018ac002100088c00140000060088c0146a00072000200088c000750444c0204c0000c0170a0150a010ea010ca000060484c0130b012ab010ab0128b0108b00a8b0106a00e0a,
  0x130b012ab010ab0128b0108b00a8b0106a00a0a0080a0000700006018ac000740444c0484c0204c0000c0152a0170a010ea010ca000060130b012ab010ab0128b0108b00a8b00c0a00a0a0080a00007,
  0x188c0088c0000001c8c0088c0000001c8c00c8c0188c0088c006100000000001008ac0000000cac018ac008ac0000001cac008ac0000001cac00cac018ac008ac0061000001018ac00001000060484c,
  0x70000601cac018ac00000018ac002100088c00020000750444c0204c0000c0170a010ea010ca000060130b012ab010ab0128b0108b00a8b0106a00a0a0080a0000700006000720088c0000000c8c,
  0x700006000000000000001018ac00001000060484c0130b012ab010ab0128b0108b00a8b0106a00a0a0080a0000700006018ac00013000060130b012ab010ab0128b0108b00a8b00c0a00a0a0080a,
  0xa8b00c0a00a0a0080a0007200007000060188c000000188c00210000060000c000060002004c4c0204c0442c000150000c0172a0170a0150a012ea012ca010ca000060204c0130b012ab0108a00a0a,
  0xa8b00e0a00a0a0080a00007000060088c000720000000c8c0088c00410000250188c000010188c01304010ea010ca012ab0128b00a8b00a0a0080a00007000060188c010c4012ab00cab0128b00c8b,
  0x250088c001400088c0146a000720016000006008950484c000150150a0130a010ca012ab0128b00a8b00e0a00a0a0080a000070000600c8c0088c000140170a0150a012cb010ca012ab0128b,
  0x60188c0000100006018950484c0204c000060130b0128b0108b00e0a00c0a00a0a0080a00007000060188c000000188c0021001c2c0146a0106a00e6a0e608000060010000100001000010000006,
  0x128b0108b00e0a00c0a00a0a0080a00007000060088c000000088c00410000010188c00001000060188c00001000060204c0144b000060484c0130b0128b0108b0106a00e0a00c0a00a0a0080a00007,
  0x6000600006000000000010088c001400088c0000100006008950204c0144b000060484c0130b0128b0108b0106a00e0a00c0a00a0a0080a00007000060088c00001000060484c0204c000060130b,
  0x130b0128b0108b0080a00072000070000600100000060304c0130b012cb010cb0128b0108b00c8b0106b0080a0000700006018ac0000001cac018ac002500088c000000088c004100144a0000600051,
  0x600072008ac0002000cac018ac008ac0000001cac00cac018ac008ac0065000045018ac00073000060484c0130b0128b0108b0106b0080a0000700006018ac00140000060484c0204c0000601cac,
  0x88c0146a146480007200045000720204c0146b000060484c0128b00e0a0080a000070000600c8c0088c0004000045008ac0002000cac018ac008ac00060020cc0484c0204c000060128b0080a00007,
  0x108b0080a00072000070000600100000060304c0130b012cb010cb0128b0108b00c8b0080a0000700006018ac0000001cac018ac002500088c0000001c8c00c8c0188c0088c00610000450088c00140,
  0x4000045008ac0002000cac018ac008ac0002000cac018ac008ac0065000045018ac01464001320007200012000060484c0130b0128b0108b0080a0000700006018ac0011300072000060130b0128b,
  0x1c8c00c8c0188c0088c006500164a0000600000000450088c00001000060006c0172a012ea012ca012aa000060204c000060130b0128b0080a00007000060144a000720088c0000000c8c0188c0088c,
  0x60484c0130b0128b0108b0080a0000700006018ac00100000060304c0130b012cb010cb0128b0108b00c8b0080a0000700006018ac0000001cac018ac002500088c0002000c8c0188c0088c00000,
  0x18cc00100000060130b012cb010cb0128b0108b00c8b00c6b00e0a0080a0007200007000060021000cac008ac0000000cac008ac0045000045018ac000140000c0170a0150a010ea010ca010aa00072,
  0x6008d50484c0130b012cb010cb0128b0108b00c8b00c6b00e0a0080a00132000520000700006008cc00c6400e0a0080a000720000700006000720041000025018cc00001018cc000530000700006,
  0x4000140008ac0146a00072000140000c0170a0150a010ea010ca010aa00072000060484c0130b0128b0108b00e0a0080a000070000600cac008ac0000000025008cc00140008cc0146a0007200100,
  0x1c8c0188c00250008940088c0204c0542c000150174a0172a0150a012ea014ca012ca014aa012aa00152000060204c000060130b0128b0080a0000700006000720088c0002000c8c0188c0088c,
  0x10ea010ca010aa000060484c0204c000060130b0128b0108b0080a00007000060188c000200006c04c4c0204c0172a0152a012ea012aa000060304c0130b012cb0128b00c8b0080a00007000060188c,
  0x130b0000600210000a00188c0130a012ea012ca012aa00006020ac00000020ac0188c0106b0000600000024ac020ac000100204c000060484c0128b0080a00007000060188c000a0018950188c0170a,
  0x1018ac00140000060484c0128b0146b0080a0000700006018ac00073000060130b0128b0108b0146b0080a0000700006018ac002100188c0000000025018ac00140018ac0000600000018ac0204c,
  0x1c8c0188c002500164a0144a00006000400000000001008ac014640080a00072000070000600140000060484c0128b0146b00e0a0080a000070000600cac008ac00045008ac00000008ac00410,
  0x10ca010aa0146b000060484c0204c000060130b0128b0108b0080a00007000060188c000200508c04c4c0204c0172a012ea012aa0146b000060304c0130b012cb0128b00c8b0080a00007000060188c,
  0x6018ac002100088c0002000c8c0188c0088c0000001c8c00c8c0188c0088c0065000045000720204c0146b000060484c0128b0080a00007000060188c0004001c8c0508c018950188c0170a010ea,
  0x45008ac0000000cac008ac0041000025018ac00025018ac00001000060484c012eb0128b00e8b00e0a0080a0000700006018ac00001000060130b012eb010eb0128b0108b00e8b00e0a0080a00007,
  0x484c0130b0128b0108b0080a0000700006018ac0011300072000060130b0128b0108b0080a000720000700006002100088c0000000025008ac00140008ac0146a1464800072000020000600cac008ac,
  0x108b00e0a0080a000070000600cac008ac00060020cc0484c0204c000060128b0080a0000700006000720000000cac008ac0041000045018ac00045018ac01504010ea010ca010aa0146b0007200006,
  0x21001c2c0146a0106a00e6a00c6a0e6080000600040000400002000c8c0188c0088c0000000045008ac00140008ac0146a146480007201504010ea010ca010aa0146b00072000060484c0130b0128b,
  0x60188c000250484c0144b000060484c0130b0106a00e0a00c0a00a0a0080a00007000060188c0000100006018950484c000060130b0122a00e0a00c0a00a0a0080a00007000060188c000000188c,
  0x60088c000250144b000060484c000060130b0122a00e0a00c0a00a0a0080a00007000060088c000000088c00410000010188c000200484c000060130b0106a0122a00e0a00c0a00a0a0080a00007,
  0x122a00007000060188c0000001c8c0188c002500164a0144a0000600060000600006000000000010088c001400088c00001008950484c0144b000060484c0130b0106a00e0a00c0a00a0a0080a00007,
  0x484c00007000060188c0108400e6a00c6a00a6a0086a0e60800072000060508c0146b000060484c000060130b0122a00007000060188c00001000060508c0484c0284c0146b000060284c0130b012ab,
  0x700006018ac00140000060484c0146a1464800072000060130b0122a000720000700006002100088c0002000c8c0188c0088c0000001c8c00c8c0188c0088c0065000045000720188c0146b00006,
  0xe6a00c6a00a6a0086a0e60800072000060150b0146b000060484c000060122a00007000060007200000008ac0041000045018ac00045018ac0007300006018ac0150b0146b00072000060484c0130b,
  0x6c0004000040000400002000c8c0188c0088c0000000045008ac00140008ac0146a146480007201014000150150b0146b00072000060484c0130b00e0a000070000600cac008ac01014000150128b,
  0x140000060484c0128b0080a00007000060188c000200204c000060108b0080a00007000060188c00140000060304c00c8b0080a00007000060188c000000188c002500086a00006000710000600051,
  0x7300006014eb010eb0108b00e8b00e0a0080a0000700006018ac002100088c0002000c8c0188c0088c0000001c8c00c8c0188c0088c00650000450188c000200204c000060080a00007000060188c,
  0x600cac008ac00045008ac0000000cac008ac0041000025018ac0007300006014eb00e8b00e0a0080a0000700006018ac00140000060484c014eb012eb0128b00e8b00e0a0080a0000700006018ac,
  0x18ac000200204c000060108b0080a000720000700006002100088c0000000025008ac00000008ac00e8b00e0a0080a000070000600001000060130b012eb0128b00e8b0126b0122a0080a0007200007,
  0x72000060108b0080a0000700006008ac0000000cac018ac008ac0061000045018ac000200204c00072000060108b0080a0000700006018ac00140000060484c0130b0128b0108b0080a0000700006,
  0x18cc002100000600072000060007001c2c0126a0106a00e6a00c6a0e6080000600040000450088c000200204c000060080a00007000060088c0002000c8c0188c0088c0000000045008ac000200204c,
  0x700006008cc00000008cc0041000001018cc000800408c000060106a00e0a00c0a00a0a0080a0000700006018cc0000100006018cc000800408c00e0a00c0a00a0a0080a0000700006018cc00000,
  0x6000710164a0124a1242800006000600006000060000600000000001008cc00000008cc0150b0106a00e0a00c0a00a0a0080a00007000060000100006008cc000800408c00e0a00c0a00a0a0080a,
  0x88c00610000450188c000200204c000060080a00007000060188c00140000060484c0128b0080a00007000060188c000200204c000060108b0080a00007000060188c0000001c8c0188c002100086a,
  0x88c000200204c000060080a00007000060088c0000000c8c0188c0088c0000000025008ac00000008ac0108b0080a00007000060004500cac008ac00000008ac004100088c0000001c8c00c8c0188c,
  0x8ac004100088c0000600a0a00007000060088c0004500c8c0088c00140000060284c0150b010ab0106a00e0a000070000600c8c0088c0000000c8c0088c004500106a0011100a6a000060000000045,
  0x88c0150b0106a00a0a00007000060000000025008ac00000008ac0000000cac018ac008ac0000001cac008ac0000001cac00cac018ac008ac0061000074014ea00006008ac01264000720000600cac,
  0x720000600cac008ac00000008ac00410000060106a00a0a00007000060088c0002001c8c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c0000001c8c00c8c0188c0088c0065000040,
  0xe608000060000101c2c0126a00e6a00c6a0e608000060000101c2c0126a00e6a00c6a0e60800006000400000000025008ac0000000cac018ac008ac0000001cac008ac006100107400075008ac01264,
  0x200006000040000400006000060000600010000006001000000600100000060010000006000010000601c2c0126a00e6a00c6a
]
private def s2 : State := State.mk 4 650304777274070040729280171167994 11864969723982800686552071282110132079079173 2363713353820344220879 2818864 220839350 58902109622 2310346608841327808 2361183382172310964992 2658456150026156774336289445092818944 696898287454121587254248328189058069037056 1090519576 0 [(1, 8, 4), (1, 10, 1), (1, 3, 0)]
private def w2 : List Nat := [
  0x106c0006c00a700000c00006001110000c00006001110000600111000060002002c4c0284c010aa0108a00007000060011100a6a00006000200244c0204c0108a00007000060086a000060007100006,
  0xa0a00007000060000001c8c0188c002100006c0108400a0a00007000060006c00074000150150a0130a010ea010ca0108a0122a00a0a00007000060006c000000046c0106c0006c000000146c0046c,
  0x250088c0108400a0a000070000600025000060130a00c8c0088c0108400a0a00007000060088c0000000c8c0088c00410000250188c00002000060188c015040130a010ea010ca014ab0108a,
  0xa0a00007000060188c0108400a8b00c0a00a0a0080a00007000060188c0130a0000001c8c0188c002100006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c00870,
  0x25008ac010840122a00a0a0000700006008ac0108400e0a00a0a000070000600cac008ac0000000cac008ac004100088c0000001c8c00c8c0188c0088c00610000450188c01304010ca012ab0108a,
  0xc0a00a0a0080a00007000060188c0000001c8c0188c002100006c000000000101c2c0146a00e6a00c6a0e608000060088c000010166a00e6a00c6a0e608000060088c0000000c8c0188c0088c00000,
  0x15000060130a010ea008ac0000001cac00cac018ac008ac0061000c8c0088c000450088c0000000c8c0088c00410000250188c01304010ca012ab0108a00a0a00007000060188c0108400a8b0122a,
  0x60000450006c00000000250088c000140174a0152a0130a014ea010ea014ca010ca0108a000060150a0130a010ca014ab0108a00a0a00007000060088c000000000100006008ac00045008ac00025,
  0x80a00007000060186c0108400c8b00a8b00a0a0080a000070000601c6c0186c000000186c0025000006000200344c0304c0130a010ca0108a00a0a00007000060005100c6a00006000710000c00006,
  0xa0a00007000060188c0130a0108400c8b00a8b0122a00c0a00a0a0080a00007000060188c002100186c010c4012ab00cab0108a00c0a00a0a00007000060186c0108400c8b00a8b0122a00c0a00a0a,
  0x186c0086c0065000000000450088c000010088c0000000c8c0188c0088c010c4016ab00cab0108a00c0a00a0a00007000060088c0000001c8c00c8c0188c0088c00610010c4012ab00cab0108a00c0a,
  0x86c00040000450088c0170a000250088c00001000150130a010ea00c8c0088c0108400e0a00a0a000070000600c8c0088c000000088c004500086c0002001c6c00c6c0186c0086c0000001c6c00c6c,
  0x88c000450088c00610000450188c010c4012ab00cab0108a00c0a00a0a00007000060188c0108400c8b00a8b0122a00c0a00a0a0080a00007000060188c002100086c000450086c0002000c6c0186c,
  0xa70000450144a000060006c00045000060006c000000146c0006c000000046c0106c0006c000000146c0046c0106c0006c008700124a1242800006000400000000001000060088c0000000c8c0188c,
  0xa0a00007000060006c000000146c0046c0106c0006c00a700144a000060006000045000060006c000000146c0006c010c400cab0108a00c0a00a0a00007000060006c000000146c0046c0106c0006c,
  0x60188c0130a0000001c8c0188c002100006c000000046c0106c0006c000000146c0046c0106c0006c00870000000146c0006c0108400c0a00a0a00007000060006c010c400cab0108a0122a00c0a,
  0x108a00c0a00a0a000070000600c8c0088c000450088c0000000c8c0088c00410000250130a0188c010c4012ab00cab0108a00c0a00a0a00007000060188c0108400c8b00a8b00c0a00a0a0080a00007,
  0x46c0106c0006c000000146c0046c0106c0006c0087000e6a0e608000060004000060000000146c0006c000000146c0006c00000000250088c000250088c01014000150130a010ea012cb012ab00cab,
  0xa0a00007000060006c000000046c0106c0006c000000146c0046c0106c0006c00a70000010006c01c2c0146a0126a00006000250006c0166a0126a00006000250006c01c2c0166a0146a0000600000,
  0x146c0046c0106c0006c0087001c2c0166a0146a0126a0000600060000250006c0166a0126a0000600001000060006c01c2c0166a0146a000060000100006000150170a0130a010ea010ca0108a0122a,
  0x6000060000600108400a8b0166a0122a00c0a00a0a0080a00007000060006c000000046c0106c0006c000000146c0046c0106c0006c00a70000000046c0106c0006c000000046c0106c0006c00000,
  0x146c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c008700124a12428000060005100006000200344c0304c010ca0108a00a0a00007000060005100c6a00006000710000c00006,
  0x146c0046c0106c0006c00a700144a0000600060000450006c000000146c0006c010c400cab0108a00c0a00a0a00007000060006c000000146c0046c0106c0006c00a70000450006c000650006c00000,
  0x2100006c000000146c0006c000650006c000000146c0046c0106c0006c000000146c0046c0106c0006c00870000000146c0006c000650006c010c400cab0108a00c0a00a0a00007000060006c00000,
  0x250088c0000100c8c0088c010840144a00c0a00a0a0017200007000060088c000000088c00410000450188c00001000060188c0108400c8b00a8b00c0a00a0a0080a00007000060188c000000188c,
  0x80a00007000060186c0108400c8b00a8b00a0a0080a000070000601c6c0186c0000001c6c0186c0025000006000600000000160000060170a016cb016ab00cab0108a00c0a00a0a001720000700006,
  0xc8c0088c004500086c0002001c6c00c6c0186c0086c0000001c6c00c6c0186c0086c00650000200484c012cb012ab00cab0108a00c0a00a0a00007000060186c0108400c8b00a8b00c0a00a0a,
  0xc8b00a8b00c0a00a0a0080a00007000060188c002100086c0002000c6c0186c0086c000400108400c0a00a0a00007000060088c0000100c8c0088c010840164a00e0a00a0a000070000600c8c0088c,
  0x250088c00140000060150a014cb014ab00cab0108a00c0a00a0a00007000060000100c8c0088c0108400c0a00a0a00007000060088c000000088c00410000250188c00001000060188c01084,
  0x60006c000000146c0046c0106c0006c00a70000450144a000060006c00065000060006c000000146c0006c000000046c0106c0006c000000146c0046c0106c0006c008700124a124280000600040,
  0x146c0006c000000146c0006c000650006c000000046c0106c0006c000000146c0046c0106c0006c008700144a000060006000045000060006c000000146c0006c010c400cab0108a00c0a00a0a00007,
  0x6c000000146c0046c0106c0006c00a7000e6a0e608000060004000060000000146c0006c000650006c010c400cab0108a00c0a00a0a00007000060006c000000146c0046c0106c0006c00a7000000,
  0x146c0046c0106c0006c00870000250006c0166a0126a00006000010006c01c2c0166a0146a000060000100006000150170a0150a010ea010ca0108a00a0a00007000060006c000000046c0106c,
  0xc8c0088c004100000101c8c0188c000010000601c8c0188c00001000060188c0000001c8c0188c002100006c0166a0126a00006000010006c01c2c0166a0146a00006000000046c0106c0006c,
  0x126a0000600060000010006c01c2c0146a0126a000060000000001000060088c0001500006000140150a010ca014ab0108a0166a00a0a00007000060088c000010000600c8c0088c00001000060088c,
  0xa0a0080a00007000060006c000000046c0106c0006c000000146c0046c0106c0006c00a70000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c0087001c2c0166a0146a,
  0x6c000000146c0046c0106c0006c00a7000006000200344c0304c0130a010ca0108a00a0a00007000060005100c6a00006000710000c00006001000006000060000600108400a8b0166a0146a00c0a,
  0x130a000000188c002100006c000000146c0046c0106c0006c000000146c0046c0106c0006c00870000450006c0108400c0a00a0a00007000060006c010c400cab0108a0122a00c0a00a0a0000700006,
  0xc0a00a0a000070000600c8c0088c000450088c000000088c00410000250130a0188c010c4012ab00cab0108a00c0a00a0a00007000060188c0108400c8b00a8b00c0a00a0a0080a00007000060188c,
  0x108a00c0a00a0a00007000060188c0108400c8b00a8b0122a00c0a00a0a0080a00007000060188c000000188c002100006c00000000450088c000250088c000200484c0130a012cb012ab00cab0108a,
  0x450006c00000000250088c0014000006000150150a0130a014cb014ab00cab0108a00c0a00a0a00007000060088c0002500c8c0088c000450088c000000088c00410000250188c010c4012ab00cab,
  0x60006c000000146c0046c0106c0006c00a70000450144a000060006c00065000060006c000000146c0006c000000046c0106c0006c000000146c0046c0106c0006c008700124a124280000600060,
  0x60006c010c400cab0108a0122a00c0a00a0a00007000060006c000000146c0046c0106c0006c00a700144a000060006000045000060006c000000146c0006c010c400cab0108a00c0a00a0a00007,
  0x108400c8b00a8b00c0a00a0a0080a00007000060188c0130a0000001c8c0188c002100006c000000046c0106c0006c000000146c0046c0106c0006c00870000000146c0006c0108400c0a00a0a00007,
  0x88c000200484c0130a012cb012ab00cab0108a00c0a00a0a000070000600c8c0088c000450088c0000000c8c0088c00410000250130a0188c010c4012ab00cab0108a00c0a00a0a00007000060188c,
  0x6000010006c01c2c0166a0146a00006000000046c0106c0006c000000146c0046c0106c0006c0087000e6a0e608000060004000060000000146c0006c000000146c0006c00000000250088c00025,
  0x6000150170a0150a0130a010ca0108a0122a00a0a00007000060006c000000046c0106c0006c000000146c0046c0106c0006c00a70000010006c01c2c0146a0126a00006000250006c0166a0126a,
  0x46c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c0087001c2c0166a0146a0126a0000600060000010006c0166a0126a0000600001000060006c01c2c0166a0146a0000600001,
  0xc6a00006000710000c0000600100001000006000060000600108400a8b0166a0146a0122a00c0a00a0a0080a00007000060006c000000046c0106c0006c000000146c0046c0106c0006c00a7000000,
  0x250006c0108400c0a00a0a00007000060006c0000100006000150170a0150a0130a010ea0108a0122a00c0a00a0a00007000060006c000000146c0046c0106c0006c00a7000e6a0e6080000600071,
  0x88c00410000010188c01304010ea012ab0108a00c0a00a0a00007000060188c0108400a8b00c0a00a0a0080a00007000060188c0130a000000188c002100006c000000146c0046c0106c0006c00870,
  0x188c00001000060188c00001000060188c000000188c002100006c00000000250088c000010088c000200484c0130a012ab0108a00e0a00c0a00a0a000070000600c8c0088c000250088c0000000c8c,
  0x126a0000600060000450006c00000000010088c00001000060088c00075000150150a0130a014ab0108a00c0a00a0a00007000060088c0000100c8c0088c000250088c0000000c8c0088c0041000001,
  0x146c0046c0106c0006c00870000250006c0166a00006000740284c0202c00015000060170a0150a0130a010ea0108a0122a00c0a00a0a00007000060006c000000146c0046c0106c0006c00a70,
  0x600c8c0088c00001000060088c0000000c8c0088c004100000101c8c0188c000010000601c8c0188c00001000060188c0130a0000001c8c0188c002100006c0166a00006000000046c0106c0006c,
  0x1c6c0186c0021001c2c0166a0146a0000600060000250006c01c2c0146a000060000000001000060088c0000600074000150150a0130a014ab0108a0166a0122a00c0a00a0a00007000060088c00001,
  0x7000060086c000010000600c6c0086c00025000060086c0000000c6c0086c004100000101c6c0186c00001000060186c0108400a8b0166a00c0a00a0a0080a00007000060186c0150a0130a00000,
  0x2005c4c000150170a0150a0130a016ab0168b00a8b0146a0122a00c0a00a0a0080a0017200007000060086c00006000200544c000150150a0130a014ab0148b00a8b0166a0122a00c0a00a0a0080a,
  0x10006c01c2c0146a0126a00006000250006c0166a0126a00006000010006c01c2c0166a0146a00006000000046c0106c0006c000000146c0046c0106c0006c0087000e6a0e608000060006000000,
  0x126a0000600001000060006c01c2c0166a0146a000060000100006000150170a0150a0130a010ea0108a0122a00a0a00007000060006c000000046c0106c0006c000000146c0046c0106c0006c00a70,
  0x4100000101c6c0186c000010000601c6c0186c0108400a8b0166a00c0a00a0a0080a00007000060186c0150a0130a0000001c6c0186c0021001c2c0166a0146a0126a0000600060000010006c0166a,
  0x148b00a8b0166a0122a00c0a00a0a0080a00007000060086c000140150a0130a010ea012ab0128b00a8b0166a0146a00c0a00a0a0080a000070000600c6c0086c00025000060086c0000000c6c0086c,
  0x60010000100001000006000060000000002005c4c000150170a0150a0130a016ab0168b00a8b0146a0122a00c0a00a0a0080a0017200007000060086c00006000200544c000150150a0130a014ab,
  0x6c008700108400c0a00a0a0080a00007000060006c000000146c0046c0106c0006c000000146c0046c0106c0006c00a7001c2c0146a00006000710126a000060007100e6a0e608000060007100c6a,
  0xa0a0000700006000140174a0172a0170a016aa00c0a00a0a0000700006000140174a0172a0170a016ca00c0a00a0a0000700006000900006c000000146c0046c0106c0006c000000146c0046c0106c,
  0x6004900000200006000140172a0170a016ca016aa0146a00c0a00a0a0000700006000140174a0170a016ca016aa0122a00c0a00a0a0000700006000140174a0172a0170a016ca016aa00e0a00c0a,
  0x88c00690000140174a0172a0170a016ca016aa0108a00c0a00a0a0080a001720000700006000010088c000010000600c8c0088c00001000060088c000020000600c8c0088c00073000250088c00072,
  0x2100166a00006000600006000080000720000600073000060047000001000060006c000060002001c8c0088c0002001c8c00c8c0088c0002001c8c0088c0002001c8c00c8c0088c000020000600c8c,
  0x148c0048c0108c0008c000000148c0048c0108c0008c0087001c6c0186c0002004c4c0484c0128b0108a00c0a00a0a0080a000070000601c6c0186c0108400c0a0080a00007000060186c000000186c,
  0x88c006100086c0000000c6c0086c0041000060000010008c010840166a00c0a00a0a0080a00007000060008c000000148c0048c0108c0008c000000148c0048c0108c0008c00a70000010008c00000,
  0x601cac018ac00080018ac0150b0108a00c0a00007000060000101cac018ac0108400c8b00a0a0080a000070000601cac018ac002500088c0000001c8c00c8c0188c0088c0000001c8c00c8c0188c,
  0xc6c0086c000000000001c8c0088c000400000100006008ac0108400c0a00007000060000100006008ac0108400c0a000f20000700006008ac010840000700006008ac004500000101cac018ac00001,
  0x108a00c0a00007000060000101cac018ac0108400c8b00a0a0080a000070000601cac018ac002500088c0000001c8c00c8c0188c0088c006100086c0002004c4c0484c0108a00e0a00c0a0000700006,
  0x400002001cac008ac0108400c0a00007000060002001cac00cac018ac008ac0002001cac008ac0002001cac00cac018ac008ac006500000101cac018ac000010000601cac018ac00080018ac0150b,
  0x108400c0a00a0a0080a00007000060186c000000186c0021001c2c0166a0146a00006000000002005c4c0108a00c0a0017200007000060086c000000000001c8c0088c0000001c8c00c8c0188c0088c,
  0x108c0008c000000148c0048c0108c0008c00a70000010008c000000148c0048c0108c0008c000000148c0048c0108c0008c008700186c000200484c0128b0108a00c0a00a0a0080a00007000060186c,
  0x1c8c0088c0000000c8c0188c0088c0000001c8c00c8c0188c0088c006100086c0000000c6c0086c0041000060000010008c010840166a00c0a00a0a0080a00007000060008c000000148c0048c,
  0xa0a0080a0017200007000060086c000200544c0148b0108a00c0a00a0a0080a00007000060086c000200484c0128b0108a00e0a00c0a00a0a0080a000070000600c6c0086c000000000001c8c0088c,
  0x146c0046c0106c0006c00a70000000046c0106c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c0087001c2c0166a0146a0126a0000600060000000002005c4c0168b0108a00c0a,
  0x46c0106c0006c000000146c0046c0106c0006c0087001c2c0166a0146a0126a00e6a0e608000060006000060000600108400c0a00a0a0080a00007000060006c000000146c0046c0106c0006c00000,
  0x600006000060000600108400c0a00a0a0080a00007000060006c000000046c0106c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c00a70000000046c0106c0006c000000146c
]
private def s3 : State := State.mk 4 649037126673837127584170465775866 11168071436528045273997708839202733472395013 2530116783568125135 2818864 220806582 58902109622 2310351006887576768 2048 2658456150064842400563957441244954624 0 1092616216 0 [(1, 8, 4), (1, 10, 1), (1, 7, 0)]
private def w3 : List Nat := [
  0x130b0128b0122a0080a0000700006000720e609000f60086a000060007100006000510006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c00870000720003200006,
  0xa8b00c0a00a0a0080a000070000601cac018ac0000001cac018ac00210000700106a0011100a6a00006000710000600051000e0000060484c0130b0128b0080a000070000600136000200204c00006,
  0x448c0408c0208c0444c0204c0000c0170a0150a00e6b000060484c0130b012ab010ab0128b0108b00a8b0106a00c0a00a0a0080a0000700006018ac000c0000060408c0130b012ab010ab0128b0108b,
  0x106a00c0a00a0a0080a000070000600ccc008cc000c0000060408c0130b012ab010ab0128b0108b00a8b00c0a00a0a0080a0000700006008cc0000000ccc008cc00410018ac0000003cac018ac04c8c,
  0x100006008cc0000000ccc018cc008cc0000001ccc008cc0000001ccc00ccc018cc008cc006100000100006008cc01c2c0146a0007200001000060484c0130b012ab010ab0128b0108b00a8b,
  0x12ab010ab0128b0108b00a8b0106a00c0a00a0a0080a000070000600cac008ac000c0000060408c0130b012ab010ab0128b0108b00a8b00c0a00a0a0080a0000700006008ac0000000cac008ac00410,
  0x12ab010ab0148b0128b0108b00a8b0106a00c0a00a0a0080a000720000700006008ac01c2c0146a0007200020008ac04c8c0448c0408c0208c0444c0204c0000c0170a0150a00e6b000060484c0130b,
  0x1cac018ac0000001cac018ac0021000000000000000100006008cc0000000ccc018cc008cc0000001ccc008cc0000001ccc00ccc018cc008cc00610008ac000c0000060508c0152b0150b0130b014ab,
  0x106a00a0a0080a0000700006018ac00020018ac04c8c0448c0208c000750444c0484c0204c0000c0152a0170a010ca000060408c0130b012ab010ab0128b0108b00a8b00c0a00a0a0080a0000700006,
  0x80a0000700006008cc0000000ccc008cc00410018ac0000003cac018b5018ac04c8c0448c0408c0208c0444c0204c0000c0170a0150a010ca00e6b000060484c0130b012ab010ab0128b0108b00a8b,
  0x18cc008cc006100000100006008cc00001000060484c0130b012ab010ab0128b0108b00a8b0106a00a0a0080a000070000600ccc008cc00001000060408c0130b012ab010ab0128b0108b00a8b00a0a,
  0x10ca000060408c0130b012ab010ab0128b0108b00a8b00a0a0080a0000700006008ac0000000cac008ac00410000000000100006008cc0000000ccc018cc008cc0000001ccc008cc0000001ccc00ccc,
  0xc0170a0150a010ca00e6b000060484c0130b012ab010ab0128b0108b00a8b0106a00a0a0080a000070000600cac008ac00020008ac04c8c0448c0208c000750444c0484c0204c0000c0152a0170a,
  0x4c8c0448c0208c000750444c0484c0204c0000c0170a010ca000060130b012ab010ab0128b0108b00a8b0106a00a0a0080a0000700006008ac00020008b5008ac04c8c0448c0408c0208c0444c0204c,
  0x12ca010ca00e6b000060204c0130b012ab0108a00a0a00007000060006000000000000000100006008cc0000000ccc018cc008cc0000001ccc008cc0000001ccc00ccc018cc008cc00610008ac00020,
  0x188c01304010ca012ab0128b00a8b00a0a0080a00007000060188c010c4012ab00cab0128b00c8b00a8b00c0a00a0a0080a0007200007000060188c0000001c8c0188c00210000060000c00006010e4,
  0x10ca012ab0128b00a8b00a0a0080a000070000600c8c0088c00140000060442c000150170a010ea012cb010ca012ab0128b00a8b00a0a0080a00007000060088c000720000000c8c0088c0041000025,
  0x130b0128b0108b00e0a00c0a00a0a0080a00007000060188c000000188c0021001c2c0146a0106a00e6a00006001000010000100001000000600000000250088c000250088c00001000060484c0130a,
  0x108b00e0a00c0a00a0a0080a00007000060088c0000000c8c0088c00410000010188c000e0000060484c0130b0128b0108b0106a00e0a00c0a00a0a0080a00007000060188c000e00484c0204c00006,
  0x188c0025000006000600006000000000010088c00001000060088c000e0000060484c0130b0128b0108b0106a00e0a00c0a00a0a0080a000070000600c8c0088c000e00484c0204c000060130b0128b,
  0xe6b000060484c0204c000060130b0128b0108b0080a00007000060188c000200388c0006c04c4c0204c0172a0152a012aa00e6b000060304c0130b012cb0128b00c8b0080a00007000060188c00000,
  0x6020cc01c2c0146a0007201064000720000600000024cc020cc00010000720204c00e6b000060484c0128b0080a00007000060188c0004001c8c0388c0188c0000c0152a0170a0150a010ca010aa,
  0x1c8c00c8c0188c0088c00650000450188c0144a000060000000025018cc0000001ccc038cc018cc0204c0130b000720000600210000a00188c0006c0152a0130a012ca012aa00006020cc00001,
  0x128b0108b00c8b00c6b0080a0000700006018cc00100000060130b012cb010cb0128b0108b00c8b00c6b0080a0007200007000060021000cac008ac00000008ac004500088c0002000c8c0188c0088c,
  0x8cc00025008cc00100000060484c0130b012cb010cb0128b0108b00c8b00c6b0080a0000700006008cc00c640080a000720000700006000720041000025018cc00100000060484c0130b012cb010cb,
  0x164a000060002000c8c0188c0088c0004000045008ac0144a0000600045008ac0164a00006010e4010ca010aa00e6b00072000060484c0130b0128b0108b0080a000070000600cac008ac0000000025,
  0xe6b0080a0000700006018ac002100188c00001000060304c0130b012cb0128b00c8b0080a00007000060188c0000001c8c0188c002500164a0144a0000600040000450088c0144a00006000450088c,
  0x188c0000000025008ac00025008ac000020000600cac008ac00145008ac0000000cac008ac0041000025018ac000e0000060484c0128b00e6b0080a0000700006018ac00073000060130b0128b0108b,
  0x2000c8c0188c0088c0000001c8c00c8c0188c0088c0065000045000720204c00e6b000060484c0128b0080a00007000060188c00001000060484c0204c000060130b0128b0108b0080a0000700006,
  0x80a0000700006018ac0011300072000060130b0128b0108b0080a000720000700006002100088c00001000060172a0152a012ca012aa000060204c000060130b0128b0080a0000700006000720088c,
  0x108b0080a000070000600cac008ac00060020cc0484c0204c000060128b0080a0000700006000720000000cac008ac0041000045018ac010e4010ca010aa00e6b00072000060484c0130b0128b0108b,
  0x60188c000000188c0021001c2c0146a0106a00e6a00c6a0e6080000600040000400002000c8c0188c0088c0000000045008ac00045008ac010e4010ca010aa00e6b00072000060484c0130b0128b,
  0xa0a0080a00007000060088c0000000c8c0088c00410000010188c000e00484c0130b0106a00e0a00c0a00a0a0080a00007000060188c000e00484c000060130b0122a00e0a00c0a00a0a0080a00007,
  0x60152b0150b0130b0106a0122a00e0a00c0a00a0a0080a00007000060088c000e00484c0130b0106a00e0a00c0a00a0a0080a000070000600c8c0088c000e00484c000060130b0122a00e0a00c0a,
  0x7000060188c00001000060388c0484c0284c00e6b000060284c0130b012ab0122a00007000060188c0000001c8c0188c002500164a0144a0000600060000600006000000000010088c000e00484c,
  0x1ccc038cc018cc0484c0130b000720000600210000720188c00e6b000060484c00007000060188c010840146a00c6a00a6a0086a1464800072000060388c00e6b000060484c000060130b0122a,
  0x88c0002000c8c0188c0088c0000001c8c00c8c0188c0088c006500000000025008cc0000100006008cc000060000000ccc018cc0007300006008cc0000001ccc00ccc018cc008cc0061000025018cc,
  0x7000060007200000008ac0041000045018ac0007300006018ac010eb00e6b00072000060484c0130b0000700006018ac000e00484c00e6a0e60800072000060130b0122a00072000070000600210,
  0x8ac00045008ac0007300006010eb00e6b00072000060484c0130b00e0a000070000600cac008ac01014000150128b0146a00c6a00a6a0086a146480007200006010eb00e6b000060484c000060122a,
  0x1510106a0011100a6a00006000710000600051000200204c000060080a0000700006000720e609000f60086a000060007100006000510006c0004000040000400002000c8c0188c0088c0000000045,
  0x80a000070000601c8c0188c0000001c8c0188c00210000060006c0000600020000750444c0204c03c2c0000c0174a0170a0130a010ca00e6b000060204c0150b010ab0148a0106a00a0a0000700006,
  0x14ca010ab0108b00a8b00a0a0080a00007000060088c0000000c8c0088c00410000010188c00001000060188c001600000601895000750152a0150a010cb010ab00cab0108b00c8b00a8b00c0a00a0a,
  0x10eb00e6b000060204c0108a00a0a000070000600140001400000600140001400000600000000010088c01504014ca010ab0108b00a8b00a0a0080a00007000060088c0150a0000100c8c0088c01504,
  0xa8b00a0a0080a00007000060088c000720000000c8c0088c00410000010188c00001000060188c00001000060188c0000001c8c0188c00210000060000c00006000c0000060006c0204c03c2c0150a,
  0x600000000250088c00140000060088c00075000150150a0130a010ca014ab0148b00a8b00a0a0080a00007000060088c0002500c8c0088c000140170a0150a0130a010ea014cb010ca014ab0148b,
  0x18cc000010000601ccc018cc000a0000060408c0108b00e0a00c0a00a0a0080a000070000601ccc018cc00000018cc002100000600cac00072000700126a0106a00e6a0000600100001000010000100,
  0x152a014ca000060150b0148b0108b0106a00e0a00c0a00a0a0080a0000700006008cc0000100006008cc000a0000060408c0108b00e0a00c0a00a0a0080a0000700006008cc00000008cc0041000001,
  0x80a000070000601c8c0188c0000001c8c0188c002100106a001110124a124280000600051000060006000060000600000000001008cc00020008cc0548c0408c0208c000750006c0544c0204c0174a,
  0x204c0150b000060000100006008ac00000008ac004100000100006020ac00000020ac018950106c00075000060000100006020ac0000600000024ac020ac00010000060204c000060108b00c0a00a0a,
  0x88c0000001c8c0088c0000001c8c00c8c0188c0088c00610000450188c00001000060484c0150b0130b0128b0108b0106a0080a00007000060188c0000000001008ac00000008ac018950106c00075,
  0x100006018b50150b0148b0108b0122a00a0a0080a000070000601cac018ac00140000060304c0150b014cb010cb0148b0108b00c8b0106a0080a0000700006018ac002500088c0000000c8c0188c,
  0x2100000600140000060126a00c6a00a6a0007200006010eb00e6b000060204c0108a000070000600000000450088c0004000025008ac0002001cac008ac0002000cac018ac008ac0065000025018ac,
  0x80a00007000060088c00072000000088c00410000250188c000140152a00e6b000060484c010aa0128b0080a00007000060188c010a400a8b00a0a0080a0007200007000060188c0000001c8c0188c,
  0x6001000010000100001000000600045000060000c0000600000000250088c00160000060088c000750100c00015010aa0148b0080a00007000060088c0016500c8c0088c000140007200006010aa,
  0x60108b0080a00007000060188c00100000060150b010cb010ab00cab0126a0106a00a6a00072000060388c0204c00e6b000060304c00c8b0080a00007000060188c0000001c8c0188c002500164a,
  0x18ac00120018ac00210000a001c8c018950188c0000c0150a0130a010ca010aa00006020ac00000020ac0000601074000750170a0150a010ca010aa00006020ac00000024ac020ac00010000060204c,
  0xa000006030ac0304c00c8b00a0a0080a000070000600c6a000720007000c8c0088c0000000c8c0088c0045000001000060388c0204c00e6b000060484c0128b0080a00007000060188c0000000025,
  0x700088c000600000100006030ac0304c00c8b0080a000070000600c6a000720010000006030ac0304c00c8b0080a000070000600c6a0007200060020ac0204c0150b000060302c0080a0000700006,
  0x80a00007000060106a0007200060020ac0204c000060080a0000700006000c000006040ac0108b00c0a0080a00007000060106a00072000a000006040ac0108b00a0a0080a00007000060106a00072,
  0x60088c0006c0174a0152a0150a014ca014aa000060204c000060148b0080a00007000060088c0004500c8c0088c0006001074000750170a0150a010ca010aa00006020ac0204c00006040ac0108b,
  0x130b0128b0108b0106a0080a00007000060188c00025000060204c000060108b00c0a00a0a0080a000070000601c8c0188c0000001c8c0188c002100106a001110164a0124a12428000060004000001,
  0x150b014cb010cb0148b0108b00c8b0106a0080a0000700006018ac002500088c0000000c8c0188c0088c0000001c8c0088c0000001c8c00c8c0188c0088c00610000450188c00001000060484c0150b,
  0x150b0148b0108b0106a0080a000070000600072008ac0002000cac018ac008ac006500000100006018b50150b0148b0108b0122a00a0a0080a000070000601cac018ac00045018ac00140000060304c,
  0x60188c0000001c8c0188c00210000060000100006010eb00e6b000060204c0108a000070000600000000450088c000400002001cac008ac000740544c0204c03c2c0174a0152a014ca014aa00006,
  0x88c01014000150007200006010aa0080a00007000060088c000720000000c8c0088c00410000450188c00001000060484c010aa0128b0080a00007000060188c010a400a8b00a0a0080a0007200007,
  0x600cac00072000700126a0106a00e6a00c6a0e6080000600040001000010000100001000000600045000060000600000000450088c0101400015010aa0148b0080a00007000060088c0004500c8c,
  0x8cc000800408c00e0a00c0a00a0a0080a0000700006008cc00000008cc0041000001018cc000010000601ccc018cc000800408c00e0a00c0a00a0a0080a000070000601ccc018cc00000018cc00210,
  0x6000600006000060000600000000001008cc000800408c000060150b0106a00e0a00c0a00a0a0080a0000700006008cc000800488c0484c0150b0130b0106a00e0a00c0a00a0a0080a0000700006,
  0x60388c0204c00e6b000060284c014aa00a8b0080a00007000060188c0000001c8c0188c0025000006000450007200e6b000060204c0148a0000700006001510086a00006000710164a0124a12428,
  0x170a0150a010ca010aa00006020ac0000600000024ac020ac00010000060204c000060108b0080a00007000060188c00001000060388c0204c00e6b000060304c00c8b0080a00007000060188c00001,
  0x108b0080a000720000700006002100088c0004500c8c0088c0004500c8c0088c0000000c8c0088c004500000000001018ac00120018ac00006002100000100006020ac0107400075000060107400075,
  0x73000060150b014aa0108b0106b0080a0000700006008ac0004500cac008ac0041000025018ac00001000060484c0130b0128b0108b0106b0080a0000700006018ac00025000060204c0000601cac,
  0x18ac002100007000c6a000060007100a6a000060014000140000060014000140000060004001074000750174a0152a0150a014ca000060204c00006014aa0080a00007000060088c0000000025008ac,
  0x80a0000700006018ac0004000040008cc0150b000060008001cac0408c00072000a000ccc008cc0000000ccc008cc00450000a00000601ccc018cc0025000c0a00a0a0080a0000700006018ac00000,
  0x488c0484c00e0a00c0a00a0a0080a000070000600cac008ac0126a00072000800408c00c0a00a0a0080a0000700006008ac0106a0007200000008ac0041000025018ac00001000060484c00c0a00a0a,
  0x25008ac0000000001008cc0000000ccc018cc008cc01014000150150b0126a00e6a0e6080007200006008cc0000001ccc00ccc018cc008cc0061000c0a00a0a0080a0000700006008ac00080,
  0x6008cc0000100006008cc00000008cc004100000100001000060000100006018cc00000018cc002100000600cac0106a00e6a0e6080007200006000010000600cac0126a00e6a0e6080007200006,
  0x100006001200000600cac008ac00000008ac004100122a00e0a00c0a00a0a0080a000070000601c8c0188c0000001c8c0188c002100126a0106a00e6a0e608000060006000000000010000100001,
  0x122a00e0a00a0a00007000060088c000000088c00410000010188c000010000601c8c0188c00000000010107400075000060000001cac00cac018ac008ac0000001cac00cac018ac008ac0061000001,
  0xa0a00007000060088c000e00484c0150b0130b0106a00e0a00a0a000070000600c8c0088c0000000001008ac0107400075000060000001cac00cac018ac008ac0000001cac00cac018ac008ac00610,
  0x600004000040000600006000060000600006000000000010088c01074000750150b0106a0122a00e0a
]
private def s4 : State := State.mk 4 649037126673837127584170465775866 11168071436528045428740213749884063927807749 76317088680359820495 2818864 220806582 58902109622 76097322903679272128 140737496746752 10891694197620056987602323727124244987904 193428131138349464046534656 9680453656 0 [(1, 8, 4), (1, 10, 1), (1, 11, 0)]
private def w4 : List Nat := [
  0x4c4c0204c0172a0152a012ea012ca012aa0164b000060484c0130b0128b0080a0000700006001360086a000060007100006000510006c000000046c0106c0006c000000146c0046c0106c0006c00870,
  0x172a0152a0150a010ea010ca000060130b012ab010ab0128b0108b00a8b00c0a00a0a0080a000070000601c8c0188c0000001c8c0188c002100106a0011100a6a00006000710000600051000200006c,
  0x4100188c000200188c0444c0204c0000c0170a0150a010ea010ca000060484c0130b012ab010ab0128b0108b00a8b0106a00a0a0080a00007000060188c000200188c000750444c0484c0204c0000c,
  0x484c0130b012ab010ab0128b0108b00a8b0166b0106a00a0a0080a000070000600cac008ac00073000060130b012ab010ab0128b0108b00a8b0166b00a0a0080a0000700006008ac0000000cac008ac,
  0x128b0108b00a8b00a0a0080a00007000060088c0000000c8c0088c004100000000001008ac0000000cac018ac008ac0000001cac008ac0000001cac00cac018ac008ac0061000001008ac0016000006,
  0x10ea010ca000060484c0130b012ab010ab0128b0108b00a8b0106a00a0a0080a000070000600c8c0088c000200088c0444c0484c0204c0000c0172a0152a0150a010ea010ca000060130b012ab010ab,
  0x60000000160000060088c0166a000720000000001008ac0000000cac018ac008ac0000001cac008ac0000001cac00cac018ac008ac006100088c000200088c000750444c0204c0000c0170a0150a,
  0x80a0007200007000060188c0000001c8c0188c00210000060000c000060002004c4c0204c0442c000150000c0152a0170a0150a012ea010ea012ca010ca000060204c0130b012ab0108a00a0a00007,
  0x128b00a8b00a0a0080a00007000060088c000720000000c8c0088c00410000250188c01304010ca012ab0128b00a8b00a0a0080a00007000060188c010c4012ab00cab0128b00c8b00a8b00c0a00a0a,
  0x88c0166a00072000250088c0000100006008950484c000150170a0130a010ea010ca012ab0128b00a8b00a0a0080a000070000600c8c0088c00140000060442c000150170a010ea012cb010ca012ab,
  0x188c00001000060484c0204c000060130b0128b0108b00c0a00a0a0080a000070000601c8c0188c0000001c8c0188c0021001c2c0166a0146a0106a0000600100001000010000100000060000000160,
  0x130b0128b0108b00c0a00a0a0080a00007000060088c0000000c8c0088c00410000010000601c8c0188c00001000060204c0164b000060484c0130b0128b0108b0106a00c0a00a0a0080a0000700006,
  0x148b0128b0108b0106a00c0a00a0a0080a00007000060088c00001000060204c0164b000060484c0130b0128b0108b0106a00c0a00a0a0080a000070000600c8c0088c00001000060484c0204c00006,
  0x7200007000060000001cac018ac002100088c0002000c8c0188c0088c0000001c8c00c8c0188c0088c006500144a000060005100006000600006000000001600088c00001000060152b0150b0130b,
  0x8ac0000000cac018ac008ac0061000045018ac000140000c0170a0150a010ea010ca010aa00072000060484c0130b0128b0108b0080a0000700006018ac0011300072000060130b0128b0108b0080a,
  0x12aa00172000060204c000060130b0128b0080a0000700006000720088c0002000c8c0188c0088c00000000010000601c2c0146a00c6a00a6a146480007200006008ac000010166a00c6a00a6a00006,
  0x6c04c4c0204c0172a0152a012ea012aa000060304c0130b012cb0128b00c8b0080a00007000060188c000000188c00250008940088c0204c05c2c000150152a0170a016ea012ea016ca012ca016aa,
  0x600000024ac020ac000100204c000060484c0128b0080a00007000060188c000a0018950188c0150a010ea010ca010aa000060484c0204c000060130b0128b0108b0080a00007000060188c00020,
  0x128b0108b0166b0080a0000700006018ac002100188c0000000160018ac0000600000018ac0204c0130b0000600210000a00188c0130a012ea012ca012aa00006020ac0000600000020ac0188c0106b,
  0x72000070000600001008ac00160000060484c0128b0166b0080a000070000600cac008ac00045008ac00000008ac0041000160000060484c0128b0166b0080a0000700006018ac00073000060130b,
  0x7000060188c000200588c0006c04c4c0204c0152a012ea012aa0166b000060304c0130b012cb0128b00c8b0080a00007000060188c0000001c8c0188c002500164a000060004000000016640080a,
  0x24cc020cc00010000720204c0166b000060484c0128b0080a00007000060188c0004001c8c0588c0188c0000c0152a0150a010ea010ca010aa0166b000060484c0204c000060130b0128b0108b0080a,
  0x8ac004100088c0002000c8c0188c0088c0000001c8c00c8c0188c0088c00650000000000001ccc018cc0204c0130b0007200006002100000100006020cc01c2c0146a0007201064000720000600000,
  0x166480007200045008ac017040150a010ea010ca010aa0166b00072000060484c0130b0128b0108b0080a000070000600cac008ac00060020cc0484c0204c000060128b0080a00007000060007200000,
  0x450088c0002000c8c0188c0088c00000000010000601c2c0146a00c6a00a6a0164a0007200006008ac000010166a00c6a00a6a1664800006008ac0000000cac018ac008ac0061000160008ac0166a,
  0x10aa0166b000060484c0204c000060130b0128b0108b0080a00007000060188c0000001c8c0188c00210000200204c000060130b0128b0080a00007000060007216649001760164a0144a0000600040,
  0x484c0128b0166b0080a000070000600cac008ac00145008ac0000000cac008ac004100188c00045000720204c0166b000060484c0128b0080a00007000060188c000a0018950188c0150a010ea010ca,
  0x18ac008ac0000001cac00cac018ac008ac006100088c0000000c8c0088c004100000000025008ac0000000cac018ac008ac00045008ac0000001cac00cac018ac008ac0061000025008ac0016000006,
  0x8ac006100088c00045000720204c0166b000060484c0128b0080a000070000600c8c0088c0000000100000060170b0130b0128b0108b0106b0080a000070000600072008ac00045008ac0000000cac,
  0x1c8c00c8c0188c0088c0061001c2c0166a0146a0106a00c6a000060004000000001600088c0166a0007200000000010000600072008ac0000000cac018ac008ac00045008ac0000001cac00cac018ac,
  0x250164b000060484c000060130b0122a00c0a00a0a0080a000070000601c8c0188c0000001c8c0188c002100000001c8c0088c0000001c8c0088c0000000c8c0188c0088c0000001c8c0088c00000,
  0x80a000070000601c8c0188c0000000160008ac0014000006008ac0001200000008ac0000000cac008ac0146a00012004100484c0164b000060484c0130b0106a00c0a00a0a0080a00007000060188c,
  0x60588c0484c0284c0166b000060284c0130b012ab0122a00007000060188c0000001c8c0188c002500164a0144a0000600060000600006000000000200484c000060130b0106a0122a00c0a00a0a,
  0xc8c0188c0088c0065000045000720188c0166b000060484c00007000060188c010840146a00c6a00a6a0086a1464800072000060588c0166b000060484c000060130b0122a00007000060188c00001,
  0x7300006018ac0170b0166b00072000060484c0130b0000700006018ac00160000060484c0166a1664800072000060130b0122a000720000700006002100088c0002000c8c0188c0088c0000001c8c,
  0x72000060484c0130b000070000600cac008ac01014000150128b0146a00c6a00a6a0086a1464800072000060170b0166b000060484c000060122a00007000060007200000008ac0041000045018ac,
  0x106a0011100a6a000060007100006000510086a000060007100006000510006c0004000040000400002000c8c0188c0088c0000000160008ac0166a166480007200045008ac00001000060170b0166b,
  0xa0a0080a000070000601c8c0188c0000001c8c0188c00210000060006c00006000740444c0204c0000c0170a0130a014ea010ea010ca000060204c0150b010ab0148a0106a00a0a000070000600151,
  0x88c0000000c8c0088c00410000010188c015040130b012ab010ab0128b0108b00a8b0106a00a0a0080a00007000060188c000740174a0152a0150a014ea010cb010ab00cab0108b00c8b00a8b00c0a,
  0x140000060000000160000060088c0166a0007201504014ea014ca010ab0108b00a8b00a0a0080a00007000060088c0150a0000100c8c0088c01504014ca010ab0108b00a8b00a0a0080a0000700006,
  0xa8b0122a00c0a00a0a0080a0007200007000060188c0000001c8c0188c00210000060000c0000600140000060006c0204c0442c0150a000060204c0108a00a0a000070000600140001400000600140,
  0x130a010ea014cb010ca014ab0148b00a8b00a0a0080a00007000060088c000720000000c8c0088c00410000010188c01304010ca012ab0128b00a8b00a0a0080a00007000060188c010c400cab00c8b,
  0x106a00006001000010000100001000000600000001600088c0166a0007200074000150170a0150a0130a010ca014ab0148b00a8b00a0a0080a00007000060088c0002500c8c0088c000140170a0150a,
  0x8cc00410001600000601ccc018cc000010000601ccc018cc000a0000060408c0108b0166a00c0a00a0a0080a000070000601ccc018cc0000001ccc018cc002100000600cac00072000700166a0126a,
  0x152a014ea014ca000060150b0148b0108b0166a0106a00c0a00a0a0080a0000700006008cc000010000600ccc008cc000a0000060408c0108b0166a00c0a00a0a0080a0000700006008cc0000000ccc,
  0x600a6a00006000710000600045000060204c0148a0000700006001510124a124280000600051000060006000060000600000000160008cc00020008cc0548c0408c0208c000750006c0544c0204c,
  0x108b00c0a0080a00007000060188c00001000060304c014aa00cab00c8b00a8b0122a00a0a0080a000070000601c8c0188c0000001c8c0188c0025000c6a0000600025000060284c014aa0080a00007,
  0x80a000070000600c8c0088c000000088c00450000250188c0000000160018ac0000600120018ac000060021000000020ac01895000060000100006020ac0000600000024ac020ac000100204c00006,
  0x60484c0130b010ab0128b0108b0106b00c0a0080a0000700006018ac0000100006018b50204c014aa000720000601cac0108b00c0a0080a000720000700006002100088c00001000060304c00c8b,
  0x2c2c00006014aa00c0a0080a00007000060088c0000000160008ac0166a0007200100000060150b014aa010ab0108b0106b00c0a0080a0000700006008ac0026500cac008ac0041000001018ac00100,
  0x204c014aa0007200006014aa010ab0108b00a8b0122a00c0a00a0a0080a000070000601c8c0188c0000001c8c0188c002100166a0126a0106a0000600040001600088c0166a0007200001000060204c,
  0x100006000010000600000024ac020ac00010000060204c000060108b0122a0080a00007000060088c000000088c00410000010000601c8c0188c000010000601c8c0188c000010000601895,
  0x60006c00006000600006000000001600088c00140000060150b014aa0108b0106a0122a0080a00007000060088c00001000060484c0150b0130b0128b0108b0106a0080a000070000600c8c0088c,
  0x88c000450088c000000088c00410000250188c01074000750484c0174a0152a0150a0128b0080a00007000060188c01074000750174a0150a0108b0080a00007000060188c0000001c8c0188c00210,
  0x60204c0148a0000700006001510164a0000600140001400000600140001400000600000001600088c0166a0007200080000750544c0152a0150a014ea014ca0080a00007000060088c0002500c8c,
  0xcab00c8b00a8b0164a00a0a0080a000070000601c8c0188c0000001c8c0188c0025000c6a0000600045000720166b000060284c014aa0080a000070000600a6a00006000710000600045000720166b,
  0x60188c0000000160018ac0000600120018ac0021000000020ac000060000100006020ac00000024ac020ac00010000060204c000060108b00c0a0080a00007000060188c00160000060304c014aa,
  0x108b00c0a0080a000720000700006002100088c00001000060204c0166b000060304c00c8b0164a0080a000070000600c8c0088c0000000c8c0088c0045000001000060484c0128b00c0a0080a00007,
  0x106b00c0a0080a0000700006008ac0002500cac008ac0041000145018ac00100000060484c0130b010ab0128b0108b0106b00c0a0080a0000700006018ac00001000060204c014aa000720000601cac,
  0x750006c0282c0152a0150a014ea014ca000060204c02c2c00006014aa00c0a0080a00007000060088c0002500c8c0088c0000000160008ac0166a166480007200100000060150b014aa010ab0108b,
  0x601c8c0188c00001000060204c014aa0007200006014aa010ab0108b00a8b0164a00c0a00a0a0080a000070000601c8c0188c0000001c8c0188c002100166a0126a0106a16648000060004001074,
  0xc8c0088c0000000000020ac0088c000060000100006020ac0000600000024ac020ac00010000060204c000060108b0164a0080a00007000060088c000000088c00410000010000601c8c0188c00001,
  0x150a0108b0080a00007000060188c0000001c8c0188c00210000060006c00006000600006000000001600088c0000600001000060150b014aa0108b0106a0164a0080a00007000060088c0000100006,
  0x14ea014ca0164a0080a00007000060088c0002500c8c0088c000450088c000000088c00410000250188c01074000750484c0174a0152a0150a0128b0080a00007000060188c01074000750174a0152a,
  0x106a0080a00007000060188c0000001c8c0188c002500106a001110164a0124a124280000600140001400000600140001400000600000001600088c0166a1664800072000740544c000150152a0150a,
  0x2000c8c0188c0088c0000001c8c00c8c0188c0088c0065000025000060204c000060108b0164a0122a00a0a0080a000070000601c8c0188c000450188c00001000060304c0150b010cb0108b00c8b,
  0x108b0106a0080a0000700006018ac000740544c0204c0174a0152a014ea014ca014aa000060150b0148b0108b00c0a00a0a0080a000070000601cac018ac002100088c0002001c8c0088c000450088c,
  0x14ea014ca014aa000060150b0148b0108b0106a0080a00007000060164a00072008ac0000000cac018ac008ac0000001cac008ac0061000045018ac00140000060484c0152b0150b0130b0148b0128b,
  0x7000060188c010a400a8b00a0a0080a0007200007000060188c0000001c8c0188c002100000600001000060170b0166b000060204c0108a00007000060004000000000740544c0204c05c2c0152a,
  0x80a00007000060088c0004500c8c0088c0006002cac020ac0204c0442c0007200006010aa0080a00007000060088c000720000000c8c0088c00410000450188c00001000060484c010aa0128b0080a,
  0x166a0126a0106a00c6a0000600040001000010000100001000000600045000060000600000001600088c0166a1664800072000200088c000750544c0204c0152a0150a014ea014ca00006010aa0148b,
  0x6008cc0000000ccc008cc00410001600000601ccc018cc000010000601ccc018cc000800408c0166a00c0a00a0a0080a000070000601ccc018cc0000001ccc018cc002100000600cac0007200070,
  0x408c000060150b0166a0106a00c0a00a0a0080a0000700006008cc000800488c0484c0150b0130b0166a0106a00c0a00a0a0080a000070000600ccc008cc000800408c0166a00c0a00a0a0080a00007,
  0x7000060188c0000001c8c0188c002500000600025000720166b000060204c0148a0000700006001510086a00006000710164a0124a1242800006000600006000060000600000000160008cc00080,
  0xc8c0088c0004500c8c0088c0000000c8c0088c0045000045000060204c000060108b0080a00007000060188c00001000060304c00c8b0080a00007000060188c00001000060284c014aa00a8b0080a,
  0x6008ac0004500cac008ac0041000025018ac00001000060484c0130b0128b0108b0106b0080a0000700006018ac00001000060204c0000601cac0108b0080a000720000700006002100088c00045,
  0x14000140000060004001074000750152a0150a014ea014ca000060204c00006014aa0080a00007000060088c0000000160008ac0166a166480007200073000060150b014aa0108b0106b0080a00007,
  0x408c00072000a000ccc008cc0000000ccc008cc00450000a00000601ccc018cc0025000c0a00a0a0080a0000700006018ac00000018ac002100007000c6a000060007100a6a00006001400014000006,
  0x72000800408c00c0a00a0a0080a0000700006008ac0106a0007200000008ac0041000025018ac00001000060484c00c0a00a0a0080a0000700006018ac0004000040008cc0150b000060008001cac,
  0x1014000150150b0166a0126a166480007200006008cc0000001ccc00ccc018cc008cc0061000c0a00a0a0080a0000700006008ac000800488c0484c00c0a00a0a0080a000070000600cac008ac0126a,
  0x18cc002100000600cac0166a0106a166480007200006000010000600cac0166a0126a1664800072000060000000160008ac0166a1664800072000000000100006008cc000060000000ccc018cc008cc,
  0x188c002100166a0126a0106a1664800006000600000000160008cc00001000010000600ccc008cc0000100006008cc00000008cc004100016001ccc018cc0000100006000010000601ccc018cc00000,
  0xcac018ac008ac0000001cac00cac018ac008ac006100164a0122a00a0a00007000060088c000000088c00410000010000601c8c0188c000010000601c8c0188c000010000601c8c0188c0000001c8c,
  0x601074000750150b0106a0164a0122a00a0a00007000060088c00160000060484c0150b0130b0106a0164a00a0a000070000600c8c0088c000000000001cac008ac0107400075000060000001cac,
  0x80a00007000060188c000200204c000060108b0080a00007000060188c0000001c8c0188c002100086a000060007100006000510006c0004000040000600006000060000600006000000001600088c,
  0x600045018ac00160000060304c010cb0108b00c8b0080a0000700006018ac002500088c0000001c8c00c8c0188c0088c00610000200204c000060080a00007000060188c00160000060484c0128b,
  0x8ac0002000cac018ac008ac00650000200204c00072000060108b0080a0000700006018ac00160000060484c0130b0128b0108b0080a0000700006018ac000200204c000060108b0080a0007200007,
  0xc8b0080a0000700006018ac002500088c0000000c8c0188c0088c00040000200204c00072000060108b0080a0000700006008ac000010126a00c6a00a6a00006008ac0002000cac018ac008ac00045,
  0x18ac008ac0065000073000060174b0148b0080a0000700006018ac0000100006018ac00073000060174b0150b0148b0108b0080a0000700006018ac00025018ac00160000060304c0174b014cb0148b,
  0x600000000200204c000060080a00007000060088c0004000073000060174b0148b0080a0000700006008ac0002000cac018ac008ac000010126a00c6a00a6a00006008ac00025008ac0002000cac,
  0xc0a00a0a0080a0000700006018cc000010000601ccc018cc000800408c00c0a00a0a0080a000070000601ccc018cc0000001ccc018cc002100000600072000060007001c2c0146a0126a0106a00c6a,
  0x8cc0170b0106a00c0a00a0a0080a00007000060000100006008cc000010000600ccc008cc000800408c00c0a00a0a0080a0000700006008cc0000000ccc008cc00410000800408c000060106a,
  0x160000060484c0128b0080a00007000060188c000200204c000060108b0080a00007000060188c0000001c8c0188c002100086a00006000710144a0124a12428000060006000060000600006000000,
  0xc8c0188c0088c0000000000008ac0108b0080a000070000600025008ac0004500cac008ac00000008ac004100088c0000001c8c00c8c0188c0088c00610000200204c000060080a00007000060188c,
  0xc8c0088c00160000060284c0170b010ab0106a0144a000070000600c8c0088c0000000c8c0088c004500106a0011100a6a0000600000000200204c000060080a00007000060088c000450088c00000,
  0x107400075000060000000cac018ac008ac0000001cac008ac0000001cac00cac018ac008ac0061001074000750000601264000720000600cac008ac004100088c0000600a0a00007000060088c00045,
  0xa0a00007000060088c0002001c8c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c0000001c8c00c8c0188c0088c00650000400088c0170b0106a00a0a00007000060000000000008ac,
  0x1c2c0146a0126a00c6a146480000600040000000107400075000060000000cac018ac008ac0000001cac008ac0061001074000750000601264000720000600cac008ac00000008ac00410000060106a,
  0x6000040000400006000060000600010000006001000000600100000060010000006000010000601c2c0146a0126a00c6a14648000060000101c2c0146a0126a00c6a146480000600001
]
private def s5 : State := State.mk 4 649037126673837127584170465775866 11168071436528045273997708839202733472395013 224269376307920079 2818864 220806582 58902109622 4503599627371520 0 158456325028528675187088949248 0 16777224 0 [(1, 8, 4)]
private def w5 : List Nat := [
  0x186c000200444c00c0a00a0a0080a000070000601c6c0186c0000001c6c0186c002100106a0011100032000060003000006000510002c000000042c0102c0002c000000142c0042c0102c0002c00a30,
  0x7000060188c002500086c0000000c6c0186c0086c0000001c6c0086c0000001c6c00c6c0186c0086c00610000200444c000060150b0106a00007000060186c000200484c0130b0106a0000700006,
  0x650000200444c000060150b0106a0000700006000200484c0152b0150b0130b0106a00007000060188c000200444c0150b00a0a0080a000070000601c8c0188c000200304c0150b014cb010cb0106a,
  0x152b0150b0130b014eb012eb010eb0126b0106a0122a000f2000070000600cac008ac000200444c0150b014eb010eb00e0a0000700006008ac0000000cac008ac004100088c0002000c8c0188c0088c,
  0x6018ac002500088c0002500c8c0088c000200444c0170b00007000060088c0000000c8c0088c004100086c00040000450088c0002000c8c0188c0088c0002001c8c0088c0000000025008ac000e0,
  0x174b0170b0150b0106a00007000060000100006018ac000200444c0174b0170b0150b0146b00a0a0080a000070000601cac018ac000200304c0174b0170b0150b016cb014cb010cb0146b0106a00007,
  0x8750174b0170b0150b0146b0106a00172000070000600025008ac000200444c0174b0170b0150b0146b0000700006008ac00025008ac00025008ac00450000200444c0172a016ca016aa0168a00006,
  0x150a014ea014ca00006010aa0108a00007000060006c000450006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c00870000060011100006000000000000040008b4,
  0x6000c8c000060047000006010aa0108a00007000060006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c00a70000450006c00100000060006c0002c0174a0152a,
  0x150b0166a0146a00e6a00c6a0e6080007200006000140174a0152a014ea014ca000060150b0166a0146a0126a00c6a0007200006000010000600c8c0150b0166a0146a0126a00e6a0e6080007200006,
  0x6c00060001200006c0100c000150150b0146a0126a00e6a00c6a0e608000720000600140000060002c0100c000150000c0152a0150a0166a0126a00e6a00c6a0e6080007200006000010000600c8c,
  0x10ea010ca0108a00007000060006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c00a7000006001110000600060000450006c00045,
  0x10ca0108a00007000060006c000450006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c00870000450006c000450006c0004500006,
  0x108a00006000800548c0408c000150000c0170a0130a010ea014aa000060150b010ea0108a00006000800548c0408c000150000c0170a0130a010ea010ca000060150b010ea0108a000060009000006,
  0x14aa000060150b010ea0108a00006000800548c0408c000150000c0170a0130a010ea010ca014aa000060150b010ea0108a00006000800548c0408c000150000c0170a0130a010ca014aa000060150b,
  0x204c0108a000060088c0000600490000200204c0108a00006000200204c0108a00006000200204c0108a00006000200204c0108a0000600290000800548c0408c000150000c0170a0130a010ea010ca,
  0x150000c0170a0130a010ea010ca014aa000060150b010ea0108a000060088c0008000c8c0088c00140000060088c014eb010ea00e6b000060088c000060008000c8c0088c0008000c8c0088c00020,
  0x130a010ea010ca014aa000060150b010ea0108a000060088c000800000600c8c0088c00073000060088c00006000800000600c8c0088c000800000600c8c0088c00690000250088c00160000060088c,
  0x60130b0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00890014a40126a00e6a00c6a00a6a0164a0e608000060088c00160000060088c000150000c0170a,
  0x150a0002c0000c0000600060000450006c00080000250008c000450008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00a90000250008c001000002c0000c0150a,
  0x6c0087000072000320000600230000330000600033000060010000100001000010000006000450150a000060002c0000c00006001000010000100000450150a0002c0000c00006001000010000045,
  0x130b0122a00007000060008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00a700006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c,
  0x6000060000450000c0152b000060008c000600008c0150b00006000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00a7000007000060006c00060000450002c00006,
  0x130b0106a0122a00007000060008c000000048c0108c0008c000000148c0048c0108c0008c008700006c000000046c0106c0006c000000146c0046c0106c0006c00a700106a00111000720003200006,
  0x7000060008c00025000060008c000000048c0108c0008c000000148c0048c0108c0008c008700006c0006000025000060008c00100000060008c0002c0174a014ca014aa0148a000060152b0150b,
  0x7200000014ac004ac010ac000ac0204c00072000060108a00a0a00007000060008c00c6c00072010840080a00007000060008c00c6c0007200470000060006000060000450006c000060150b0106a,
  0x8c0146a00072000000148c0048c0108c0008c0146a00072000000148c0048c0108c0008c0146a000720087000000014ac004ac010ac000ac0204c00072000060108a00c0a00007000060008c00c6c,
  0x18ac00000014cc004cc010cc000cc0000c00072000060152b0108a0146a0000700006018ac010840146a0122a0080a0000700006018ac0000001cac018ac002100008c0146a00072000000048c0108c,
  0x100c000150152b0108a0146a00e0a000070000600cac008ac0000000cac008ac004100000100006018b50100c000150152b0130b0148b0128b0108a0122a00e0a00c0a00a0a0080a000070000601cac,
  0x10ac000ac00072000060108a00007000060008c0000000025008ac00000014cc004cc010cc000cc0008c0172a012ca012aa00072000060152b0130b0108a0122a0000700006008ac0000100006008b5,
  0x10ac000ac0204c00072000060108a00007000060008c0007200000014ac004ac010ac000ac0204c00072000060108a00007000060008c00c6c0007200060000450008c0146a0007200000014ac004ac,
  0x124a1242800006000200010000100001000010000006000450150a000060002c0000c000060006000000014ac004ac010ac000ac0204c00072000060108a00007000060008c0007200000014ac004ac,
  0x200206c000320000600070000060148b0086a000060007100007000060004c000000144c0004c000000144c0044c0104c0004c000000044c0104c0004c000000144c0044c0104c0004c008700164a,
  0x150a014ea014ca014aa000060206c00006000600206c0002c0000601034000350002c0174a0152a0150a014ca014aa000060206c00100000060002c0174a0152a0150a014ea014ca000060206c00006,
  0x6c000000146c0006c000600006c0150b00006000000146c0046c0106c0006c000000046c0106c0006c00a7001034000350002c0152a0150a014ea014ca014aa000060206c00100000060002c0174a,
  0x60002000001000060206c00072000320000600001000060206c000720003200006002300003300006000330000600045000320000600030000060148a000060015100a6a0000600060000000146c,
  0x230000000144c0004c000600006000060000340150b0166a0126a0106a00e6a166480e6080000600140001400000600140001400000600100000060002c0174a0152a0150a014ea014ca00006014a4,
  0x108a000060011100007000060006c000000146c0046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c00a700003200006000300006000072000320000600060000720003200006,
  0x111000060005100032000060003000018002300004000040000200003300006000330000600060000000146c0006c000000146c0006c001000010000100001000000600045010aa000060004500006,
  0x1c8c00c8c0188c0088c006100186c000200484c0130b00007000060186c000200444c00c0a00a0a0080a000070000601c6c0186c0000001c6c0186c00210000200444c0000700006001160106a,
  0x700006008cc00025008cc0000000cec018ec008cc00112000120000600450018ac000200304c0174b0150b014cb010cb0000700006018ac002500088c0000000c8c0188c0088c0000001c8c0088c,
  0x601cac018ac0004000025008cc0002000ccc018cc008cc0002001ccc008cc0002000ccc018cc008cc0065000025000200444c000060150b000070000600001008cc000200444c0174b0150b014eb,
  0x2001ccc008cc008ac0005200012000060000000ccc018cc00cac008ac00112000120000600410000200484c0174b0152b0150b0130b0000700006018ac000200444c0174b0150b00a0a0080a00007,
  0x25008ec0000600045008ec0000600450008cc0002000ccc018cc008cc0002001ccc008cc00045008cc0002000ccc018cc008cc006500001200006000100004000cac008ac00112000520001200006,
  0x88c000200444c00007000060088c0000000c8c0088c0041000000000400005200012000060002001ccc008cc0174b00052000120000700006000400004000160000060174b0170b0150b0000700006,
  0x4ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0087000025000ac000200484c0130b0000700006000ac00000004ac010ac000ac00000014ac004ac010ac000ac00a7000c8c,
  0xa0a0080a000070000601ccc018cc00025018cc000200304c0172b0170b0130b016cb012cb010cb0126b0122a0000700006018cc00250000ac00025000ac000200484c0130b0000700006000ac00000,
  0x600025008cc000200444c0172b0170b0130b0126b0122a0000700006008cc00045008cc00145008cc00450000200484c0172b0170b0130b0000700006000200444c0172b0170b0130b0126b0122a,
  0x60150b0000700006000ac00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac00a700088c00060000400016000006008cc000ac018750172b0170b0130b0126b0122a0017200007,
  0x10cb0146b0000700006018cc00250000ac000200444c000060150b0000700006000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00870000200444c,
  0x484c0174b0172b0152b0170b0150b0130b0146b0000700006018cc000200444c0174b0170b0150b0146b00a0a0080a000070000601ccc018cc00025018cc000200304c0174b0170b0150b016cb014cb,
  0x86c00610000000006000040008d4000ac018750174b0170b0150b0146b00172000070000600025008cc000200444c0174b0170b0150b0146b0000700006008cc00025008cc00045008cc0045000020,
  0x12cb010cb0126b0122a0000700006018ac0025000c8c0088c000200444c0150b00007000060088c0000000c8c0088c004100086c0000000c6c0186c0086c0000001c6c0086c0000001c6c00c6c0186c,
  0x8ac0065000025018ac000200484c0152b0150b0130b0000700006000200444c0152b0150b0130b0126b0122a00a0a0080a000070000601cac018ac00145018ac000200304c0152b0150b0130b014cb,
  0x70000601cac018ac00045018ac000200304c0150b014cb010cb0166b0000700006018ac002500088c0004000025008ac0002000cac018ac008ac0002001cac008ac00045008ac0002000cac018ac,
  0x600025008cc000200444c0174b0170b0150b0166b0000700006008cc00025008cc00045008cc00450000200484c0152b0150b0130b0166b0000700006018ac000200444c0150b0166b00a0a0080a,
  0x18cc008cc0002001ccc008cc00025008cc00650008ac00450000400002000ccc018cc008cc0002001ccc008cc00025008cc0002000ccc018cc008cc0065000160000060174b0170b0150b0166b00007,
  0x60088c0000000c8c0088c004100086c0000000040000200444c000060150b0166b000070000600025008ac000200444c0150b0166b0000700006008ac00045008ac0004000045008cc0002000ccc,
  0x172b0130b0126b0122a0000700006008cc0002000ccc018cc008cc00045008cc0002000ccc018cc008cc0065000052000120000600013000070000600013000060001000c8c0088c000200444c00007,
  0x10ac000ac00870000200444c000060150b0000700006000ac00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac00a700088c0000000040000200444c0484c0482c00052000060088c,
  0x170b0150b0146b0000700006008cc00025008cc00045008cc00450000ac000200444c000060150b0000700006000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac,
  0x8cc0174b0170b0150b00007000060002000ccc018cc008cc0002001ccc008cc00025008cc0002000ccc018cc008cc00650017440170b0150b0146b00172000070000600025008cc000200444c0174b,
  0x186c0000100006000150170a0150a0130a010ea010ca0122a00c0a0080a00007000060186c0000001c6c0186c002100086a0000600071000060000c0000600018000000000000060000400016000006,
  0x188c0130a0000100006000150170a0150a0130a010ea010ca0122a00c0a0080a00007000060188c000450188c010c400c8b0080a00007000060188c002500186c01304010ca0128b0080a0000700006,
  0x2000c8c0188c0088c017040150a0130a010ea010ca0168b0080a00007000060088c000450088c0002000c8c0188c0088c0000001c8c00c8c0188c0088c0065001304010ca0128b0080a0000700006,
  0x170a0150a0130a010ea010ca0080a0000700006010e4010ca00e8b00e0a0080a00007000060188c00002000060188c002500086c0000001c6c00c6c0186c0086c0061000040000450088c000250088c,
  0x700006008ac000250130a010ea00cac008ac0000000cac008ac004100088c0002000c8c0188c0088c00650017040150a0130a010ea010ca0168b0080a00007000060188c00002000060188c00014,
  0x10ca0148b0080a00007000060088c0000000c8c0088c004100086c0000000c6c0186c0086c00040000450088c000450088c0002000c8c0188c0088c0000000025008ac0170a010e4010ca0148b0080a,
  0x60188c000450188c010c400c8b0080a00007000060188c002500086c00000000450088c00000000250005200012000060002500052000120000600013000060001000c8c0088c015040130a010ea,
  0x8ac0000000cac008ac004100088c000450088c0002000c8c0188c0088c00650000450188c01304010ca0128b0080a00007000060188c017040150a0130a010ea010ca0168b0122a00c0a0080a00007,
  0x46c0106c0006c0087000c6a000060000000040000250088c0002000c8c0188c0088c00000015040130a010ea010ca0148b0080a0000700006008ac000250130a010ea00cac008ac000250170a010ea,
  0x1c2c0146a0126a00e6a0e60800006000250006c0166a0126a00e6a0e60800006000010006c01c2c0166a0146a00e6a0e60800006000000046c0106c0006c01c2c0166a0146a0126a00006000000146c,
  0x600060000010006c0166a0126a00e6a0e6080000600001000060006c01c2c0166a0146a00e6a0e60800006010c40122a00c0a00007000060006c000000146c0046c0106c0006c00a70000010006c,
  0x60086c000010000600c6c0086c00001000060086c0000000c6c0086c00410000010186c00001000060186c018740186c000150150a0130a000000186c0021001c2c0166a0146a0126a00e6a0e608,
  0x46c0106c0006c000000146c0046c0106c0006c008700144a00006000510124a1242800006000510000600100001000010000100000060006000060000600000000001000060086c0000600001,
  0x168a0106a0000700006000b00106a00111000060017100a6a000060168400007000060168a0086a000060007100006001710006c000000146c0006c000000146c0006c000000146c0046c0106c0006c,
  0x106a0122a0000700006000020000601074000750170b0168a0106a000070000601074000750170b0168a0106a00c0a000070000601074000750170b0168a0106a0080a000070000601074000750170b,
  0x7000060188c016840108b0106a00a0a00007000060188c016840108b00a8b0106a0122a0080a000070000601c8c0188c002b0000740170b0168a0106a0144a000070000601074000750170b0168a,
  0x88c0002000c8c0188c0088c0002001c8c00c8c0188c0088c006b0016a4010ab0168a0106a00a0a00007000060188c016a40168a0106a000070000601c8c000250188c016a4010ab0168a0106a00a0a,
  0x148c0008c000000148c0008c000000148c0048c0008c000a00048c0008c000000148c0048c0008c008b0000250088c0002000c8c0188c0088c0002001c8c0088c000250088c0002000c8c0188c,
  0x1c2c0146a0126a0106a00e6a146480e6080000600160000060016000006001600004500006000060010000100001000010000006000250000600006016a4010aa0168a00007000060004500006000a0,
  0x244c0204c000060108b0086a000060007100007000060006c000000046c0106c0006c000000146c0046c0106c0006c00a70001600000600160000060016000045000060000600060000600006000001,
  0x600490000250408c001400408c00006001200408c0000600001000060100c00015000060408c000c00408c0000601014000150000600090000060202c000060108a000060011100a6a0000600020,
  0x88c000800000600c8c0088c0002001c8c00c8c0088c00690000250088c000730008000c8c0088c00001000060100c00015010eb00e6b000060088c0008000c8c0088c0008000c8c0088c000600088c,
  0xe6a146480e60800006001000010000100001000000600045000060000c0170a0150a0130a010ea010ca00006010a4000060008000001000060088c001400088c000800000600c8c0088c0007300006,
  0x7000060186c000200284c00007000060186c0000001c6c0186c002500164a0000600060000000146c0006c000000146c0006c000600006000060001600000601c2c0100c000150166a0146a0126a,
  0x60150b0146b000060088c000200304c0302c010cb00c6b0000600c8c0088c000a000c8c0088c0000000c8c0088c00450000060186c010aa00006000800186c0108a000060002001c6c0444c00111,
  0x170a0130a014ea010ea010ca0148a000060150b000060088c0002000c8c0188c0088c0002000c8c0188c0088c0000001c8c00c8c0188c0088c00650000140174a0170a0130a014ea010ea010ca0148a,
  0x5300006000530000600053000060005000c8c0088c0000000c8c0088c004500086c0002000c6c0186c0086c0000001c6c00c6c0186c0086c00650001000010000100001000000600040000140174a,
  0x150b0130b0146b00c0a00a0a0000700006018cc0000000013000060001300006006100001300006000130000600410000060150b0146b00c0a00a0a0000700006002100005200006000500088c00040,
  0x90c00045004b0010140001500006000250000600025000060002500006000b000006008ec0150b0122a00c0a00a0a0001200007000060001300006006100041000025018cc00000048ac0484c0152b,
  0x10c008b0010140001500006000a00000600d0c0090c0101400015010eb0090c000a00000600d0c0090c006b0010140001500006000a000d0c0090c0101400015010eb00e6b0090c000a00000600d0c,
  0x10ea010ca0108a0000600ab000006000000150c0010c01014000150174a0152a014ea014ca0148a0015200006000000150c0010c000000150c0050c0010c000000150c0050c0010c000000150c0050c,
  0x60000000025008cc0014500ccc008cc000000001300006000a00007300006000140170a0130a010ea010ca0108a000060010000006000140170a0130a010ea010ca0108a00006000140170a0130a,
  0x6018ac008740086c0444c0284c0282c000150174a0152a014ea014ca0148a000060150b014ab010ab00a6b0000700006018ac0021000c8c0088c0000000c8c0088c004500086c000400004000053,
  0x6002100005200006000500088c0000000025008ac000200284c00006014ab010ab00a6b000070000600025008ac00045008ac0041000025018ac000200484c0152b014ab012ab010ab00a6b00007,
  0x8cc0041000025018cc00000048ac0484c0152b0150b0130b0106b00c0a00a0a0000700006018cc0000000013000060001300006006100001300006000130000600410000060150b00c0a00a0a00007,
  0xa000cec008ec0101400015010eb00e6b008ec000a00000600cec008ec00065004b00004500006000450000600045000060004500006000b0000060150b0106b00c0a00a0a00007000060014500ccc,
  0x4ec000ec008b001014000150170b008ec000a00000600cec008ec000140170a0130a010ea010ca0108a000060101400015010eb008ec000a00000600cec008ec006b001014000150170b0166b008ec,
  0x108a0000600ab00000600000014ec000ec000a000006000ec008cc0086c0174a0152a014ea014ca0148a001520000600000014ec000ec00000014ec004ec000ec00000014ec004ec000ec00000014ec,
  0x40000400004000053000060000000025008cc000a00007300006000140170a0130a010ea010ca0108a000060007300006000140170a0130a010ea010ca0108a00006000140170a0130a010ea010ca,
  0x130b0126b0000600c8c0088c000200284c0282c010ab00a6b0000600c8c0088c0000000c8c0088c0045000007000060186c000200284c00007000060186c0000001c6c0186c002500164a0144a00006,
  0xc6c0186c0086c0000001c6c00c6c0186c0086c00650000200484c00007000060186c000400002000c8c0188c0088c0002000c8c0188c0088c0000001c8c00c8c0188c0088c00650000200484c0482c,
  0x14ac000ac00045000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0087000c8c0088c0000000c8c0088c004500086c00020,
  0x14ac000ac00045000ac000200284c0282c00006010ab00a6b0144a0000700006000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00a7000000014ac000ac,
  0x122a0000700006008ac000060000000cac018ac008ac0061000045018ac000200484c0130b0144a0000700006000200484c0482c000060130b0126b0144a0122a00007000060021000c8c0088c00060,
  0x146c0046c0106c0006c008700164a0144a0124a124280000600040000400002000c6c0186c0086c000400000000045008ac000140170a010ea010ca010aa0108a000060152b0150b0130b0126b,
  0x60007100007000060006c000000046c0106c0006c000000146c0046c0106c0006c00a70000000146c0006c000000146c0006c000000146c0006c000000046c0106c0006c000000046c0106c0006c,
  0x408c001400408c00006001200408c000060101400015000060408c000c00408c00006000a00408c0000600090000060202c000060108a000060011100a6a00006000200244c0204c000060108b0086a,
  0xc8c0088c0069000074000150170b0166b000060088c000730008000c8c0088c0101400015010eb00e6b000060088c0008000c8c0088c0008000c8c0088c000600088c0000600490000740001500006,
  0x100001000000600045000060170a0150a0130a010ea010ca00006010a4000060008000001000060088c001400088c000800000600c8c0088c00001000060088c000800000600c8c0088c0002001c8c,
  0x20000200001800072000320000600018000400004000060000000146c0006c000000146c0006c000600006000060000140166a0146a0126a00e6a16648146480e608000060010000100
]
private def s6 : State := State.mk 4 2659105028696496138202232551739969786 11864967065526175291429656092743410267238149 2375242568179217923279 2818864 1294286262 58902371766 4503737066587328 2361183382172310964992 158456334473261641063818625024 696898287454121587254248328189058069037056 17039896 0 [(1, 8, 4), (1, 6, 1), (1, 3, 0)]
private def w6 : List Nat := [
  0x60008c000200484c0130b000060008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c0087000007000060186c0000001c6c0186c00210,
  0x800186c0108a0000600111000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00a70000940206c018750202c000060008c0174a0172a016ca016aa0168a000060170b,
  0x1cac00cac018ac008ac00610000450166b008ac000200484c0482c0130b0126b0000600cac008ac0000000cac008ac00410000060186c010ea0000600111010ca0000600111000060186c010aa00006,
  0x10ca00006001000010000014000060008c0186c0000c0170a0150a0130a010ea000060010000014000060008c0186c0000c0170a0150a0130a000060000000045008ac0000000cac018ac008ac00000,
  0x88c0000001c8c00c8c0188c0088c006100186c000200484c00007000060186c00060000200484c0130b000060008c0010000100001000000600014000060008c0186c0000c0170a0150a0130a010ea,
  0x14cc004cc010cc000cc00a700088c0000600111000120000600010000250000600cac008ac0005200012000060000000cac008ac0001200006004100088c000060011100006001110000600111,
  0x4cc010cc000cc00000014cc004cc010cc000cc0087000025000cc00a64000060206c0202c00006010ea010ca010aa0108a00c0a0000700006000cc00000004cc010cc000cc00000004cc010cc000cc,
  0x10ea010ca010aa0108a00c0a0000700006010e4010ca010aa0108a00e0a00c0a0000700006018ec0000200006018ec00250000cc00025000cc00000004cc010cc000cc00000004cc010cc000cc00000,
  0x400108400c0a00172000070000600045010ea00006008ec00025010ea008ec010ea010840000700006008ec0000600045010aa008ec004500108400c0a001320000700006018ec00080018ec0170b,
  0x2000ccc018cc008cc006500108400c0a001520000700006018cc0000200006018cc00080018cc0130a010ca010aa0108a00c0a000070000600045018cc0000200006018cc002500000c0000600060,
  0x40000400004500006008ec0000600025008ec00006010840000700006008ec0000600045010aa008ec0000600450008cc0002000ccc018cc008cc0002000ccc018cc008cc00045008cc00045008cc,
  0x7000060108400a0a0080a0000700006018ec010ca000520108400c0a00a0a0080a0000700006018ec00052000060108400a0a0080a0000700006018ec010ca000520005000052000120000600100,
  0x4ac010ac000ac00000014ac004ac010ac000ac00a700088c000060000000040010840166b00a0a0080a0000700006018ec010ca0005200020020cc020ac0204c000060186c0442c010aa0108a00c0a,
  0x4ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0087000045000ac00a64000060206c0202c00006010ea010aa0108a0000700006000ac00000004ac010ac000ac00000,
  0xac00a700088c00006001110088c0000600100017040150a0130a010aa0108a00007000060088c0186c0000c000060006000100000450000c0000600111000ac00045000ac00000004ac010ac000ac,
  0xac0087000045000ac000010146a0126a00e6a00a6a000060206c0202c00006010ea010ca0108a00c0a0000700006000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac,
  0x10ca0108a00e0a00c0a0000700006018cc0108400c0a0000700006018cc00250000ac00045000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac,
  0x8cc00045010ea008cc010ea010840000700006008cc0000600045008cc00000008cc0001200006004500108400c0a0000700006018cc00080018cc0170b010ea010ca0108a00c0a0000700006010e4,
  0x108a00007000060088c0186c0000c0000600100017040150a0130a010ca0108a00c0a00007000060088c0186c0000c0000600060000400108400c0a00172000070000600025008cc00045010ea00006,
  0x10aa00c0a0000700006010e4010ca010aa00e0a00c0a0000700006018ac0000200006018ac002500000c00006001110088c00006001110088c0000600111000060010000100017040150a0130a010ea,
  0x45008ac00045008ac0002000cac018ac008ac00650000200088c0186c0504c000150150b0130a010ea010ca010aa00c0a0000700006018ac0000200006018ac0002500006018ac0130a010ea010ca,
  0x10aa00007000060088c0186c0000c0000600100017040150a0130a010ca010aa00c0a00007000060088c0186c0000c00006001000004000045008ac0002000cac018ac008ac0002000cac018ac008ac,
  0x100088c0000000c8c0088c004100000000c8c0188c0088c00100001000010000006017040150a0130a010ea010ca00c0a00007000060088c0186c0000c000060010000100017040150a0130a010ea,
  0xc0a0000700006000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00a700088c0000600111000060011100006000200444c00007000060106a001110001200006,
  0xcc00045000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0087000045000cc00a640e608000060206c0202c00006010ca010aa0108a,
  0x600025008ec00045008ec00045008ec00045010aa008ec004500108400c0a001320000700006018ec00080018ec0170b010ca010aa0108a00c0a000070000600045018ec0000200006018ec00250,
  0x60206c0202c00006010ea010aa0108a0000700006000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00a700088c0000600060000400108400c0a0017200007,
  0xe0a0000700006018ec0000200006018ec00250000cc00045000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0087000045000cc00a64,
  0x400108400172000070000600025008ec00045008ec00045008ec00045010aa008ec0045001084001320000700006018ec00080018ec0170b010ea010aa0108a0000700006010e4010aa0108a00e6b,
  0x4cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00a700088c00006001110088c0000600100017040150a0130a010aa0108a0166b00007000060088c0186c0000c0000600060,
  0x10cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0087000045000cc00001000060146a0126a00e6a00a6a000060206c0202c00006010ea010ca0108a00c0a0000700006000cc00000,
  0x18ec0170b010ea010ca0108a00c0a0000700006010e4010ca0108a00e6b00e0a00c0a0000700006018ec0108400c0a0000700006018ec00250000cc00045000cc00000004cc010cc000cc00000004cc,
  0x108a0166b00c0a00007000060088c0186c0000c0000600060000400108400c0a00172000070000600025008ec00045008ec00045008ec00045008ec004500108400c0a001320000700006018ec00080,
  0x10cc000cc008700000c00006001110088c00006001110088c0000600111000060010000100017040150a0130a010ea0108a0166b00007000060088c0186c0000c0000600100017040150a0130a010ca,
  0xcc00000004cc010cc000cc00000014cc004cc010cc000cc00a7000045000cc00025000cc00045000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc,
  0x60088c0186c0000c00006001000006000025000cc01304010ea010ca010aa00c0a001320000700006000cc0130a000250130a010ea010ca010aa0122a00c0a0000700006000cc00000004cc010cc,
  0x10ca0166b00c0a00007000060088c0186c0000c000060010000100017040150a0130a010ea010aa0166b00007000060088c0186c0000c0000600100017040150a0130a010ca010aa0166b00c0a00007,
  0x60442c0000c0150a0130a010aa0108a00006018cc0186c0000700006018cc0106b000520000200006018cc0106b000520025000052000120000600100001000010000006017040150a0130a010ea,
  0x48cc0186c0482c0126b00006030ac016cb010cb00c6b00006008ec0124a12428000520000600020028ac0286c0186c0284c0282c010ab00a6b00006008ec0124a124280005200450000070000600001,
  0x150a010ea010ca0000600120000060088c0166b000060450c000060450c0005200006018cc010aa0000600080018cc0108a000060002001ccc0444c0011100e6b00006008ec0124a124280005200020,
  0x6018cc0106b0005200040008f4008ec05cac018750186c0174a016ca016aa0168a000060170b0166b0124a12428000520000600120008ec00100001000010000100008940088c000150000c0170a,
  0xac000200186c0484c0482c000060130b0126b0122a00c0a0000700006000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00a7000c8c0088c000000004000120,
  0xac000200484c00c0a0000700006000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0087000025000ac000200484c00c0a0000700006,
  0x172b00c0a000070000600160000060172b0170b0130b0126b0122a00c0a0000700006018cc00025018cc000200284c0172b0130b016ab012ab0126b0122a00c0a0000700006018cc00250000ac00025,
  0x122a00c0a0011200007000060106a00111008ec00025008ec00025008ec00045008ec00450000120000600010000200504c0174b0172b0152b0130b0126b0122a00c0a0000700006018cc000200484c,
  0xac018750186c0174a0172b0170a0130b0126b0122a00c0a00172000070000600025008ec0010000100001000000600100000060000200006008ec0186c0130a000060004500006017040130b0126b,
  0x6000710086a000060007100c8c0088c0000000c8c0088c004100086c0000001c6c00c6c0186c0086c006100000000060000000004000052000120000600040008ec00052000120000600040008f4,
  0x120000600010000ac010a40128b00a8b00c0a00a0a0080a0000700006000ac00000004ac010ac000ac00000004ac010ac000ac0087000006010840126b0122a00c0a00a0a00007000060011100a6a,
  0x122a00c0a00a0a0080a0000700006000ac00000004ac010ac000ac00a7000025000ac0000000145000520001200006010a40128b00a8b0126b0122a00c0a00a0a0080a0005200012000070000600145,
  0x1200006010a40128b00a8b0126b0122a00c0a00a0a0080a0005200012000070000600145000120000600010000ac010a40128b00a8b00c0a00a0a0080a0000700006000ac010a40128b00a8b0126b,
  0xe60800006000200484c0130b0128b0108b00c0a00a0a0080a000070000601c2c00c6a0c60800006001000010000100001000000600025010ea000060086c0000c0130a0000600060000000014500052,
  0xc0a0080a0000700006000ac0166a0126a00006000200484c0130b0128b0108b00e0a00c0a0080a0000700006000ac0166a0146a0000600000004ac010ac000ac00000004ac010ac000ac0087000e6a,
  0x10ac000ac00a700002004c4c0484c0172b0170b0130b0168b0128b0108b00e0a00c0a0080a0000700006000ac0146a0126a000060002004c4c0484c0152b0150b0130b0148b0128b0108b0142a00e0a,
  0x6000ac0166a0146a00006000140000c0170a0150a010ea010ca010aa0166a0146a000060130b0128b0108b0126b0122a00e0a00c0a0080a0000700006000ac00000004ac010ac000ac00000004ac,
  0x146a0126a00006000600002004c4c0484c0152b0150b0130b0148b0128b0108b0142a00e0a00c0a0080a0000700006000ac0166a0126a00006000200484c0130b0128b0108b00e0a00c0a0080a00007,
  0x87000e6a0e60800006000200484c0130b00c0a00a0a0080a000070000601c2c00c6a0c608000060007100a6a0000600060000600002004c4c0484c0130b0128b0108b00c0a0080a00007000060166a,
  0x130b0142a00e0a00c0a00a0a0000700006000ac0166a0126a00006000200484c0130b00e0a00c0a00a0a0000700006000ac0166a0146a0000600000004ac010ac000ac00000014ac004ac010ac000ac,
  0x6000ac00000004ac010ac000ac00000014ac004ac010ac000ac00a700002004c4c0484c0172b0170b0130b00e0a00c0a00a0a0000700006000ac0146a0126a000060002004c4c0484c0152b0150b,
  0xa0a0000700006000ac0166a0126a00006000200484c0130b00e0a00c0a00a0a0000700006000ac0166a0146a00006000200484c0482c0166a0146a000060130b0126b0122a00e0a00c0a00a0a00007,
  0xa0a0080a000070000601c2c00c6a0c6080000600060000600002004c4c0484c0130b00c0a00a0a00007000060166a0146a0126a00006000600002004c4c0484c0152b0150b0130b0142a00e0a00c0a,
  0x108a000060170b0166b0000700006001160001200006000100088c0006000060000600002004c4c0484c0130b00e0a00c0a00007000060166a0146a0126a00e6a0e60800006000200484c0130b00c0a,
  0xcec018ec008ec00650000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00870000800086c0442c0000c0150a0130a010ea010ca010aa,
  0x70000600025018ec00000028ac0284c0170b0130b012ab010ab0166b0122a0000700006018ec0025000045008ec0002000cec018ec008ec0002000cec018ec008ec00025008ec00025008ec00020,
  0x6000400092c0170b0166b00c0a001320000700006000400092c0170b0166b00a0a001320000700006000400092c0170b0166b0080a00132000070000600130000200484c000060130b0166b0122a,
  0x47000053000250090c000250090c000450090c000450090c000200484c0172b0170b0130b0166b0013200007000060090c000060053000002000060000200006000400092c0170b0166b0013200007,
  0x6000000050c0110c0010c00006000000050c0110c0010c00006000000150c0050c0110c0010c0000600a7000045000060005300006000450000600045000060004500d0c000060004500d0c00006,
  0x4cc010cc000cc00000014cc004cc010cc000cc00a7000173000060170b001720000700006000cc000400006000025000060010c0000600160000060172b0170b0130b0166b0122a00007000060010c,
  0xe6080007200006008ec000060002001cec00cec018ec008ec0065000a6a0000600000024ac020ac0244c0204c000060108b0086a00006000710166b0000700006000cc00000004cc010cc000cc00000,
  0x6000a0008ec00450008940086c05c2c000150174a0172a016ca016aa0168a000060170b000060002000cec018ec008ec000250000601c2c00c6a0c60800006008ec0000000d0c030ac010cb00e6a,
  0xe6b0000600045000060004500006000b00190c00006000a00000601d0c0190c000060025000006000250000601c2c00c6a0c608000720000600e6b008ec00000030ac016cb010cb00c6b00006008ec,
  0x30ac016cb010cb00ecb00c6b000060092c00006000a00000600d2c0092c00072004b000113000060192c0170b00006000800192c00006002b000113000060086c00006000450000600001000060086c,
  0x10eb000060000000d4c0092c01d0c030ac010eb010cb00ecb00e6a0e60800072000060092c000060002000d2c0192c0092c006b0000a000d2c0092c000000092c038ac010eb00e6b00006000000092c,
  0x16ca0168a000060012c000200484c0130b000060012c00006000a00052c000a0000060052c0012c000000152c0052c0012c008b0000a00092c0170b000060002000d2c0192c0092c000000092c038ac,
  0x8ec006500000601c2c00e6a00c6a0e6080c608000060004000120008ec00040008940088c0086c000150174a0172a016ca016aa0168a000060170b00006000a000160000060012c0088c0086c0170a,
  0x38ac03c4c010eb00006018ec000a0018ec00250000140174a0172a016ca016aa0168a000060170b000060002001cec00cec018ec008ec0002001cec008ec0002001cec008ec0002000cec018ec,
  0x650000cc000600006000040000140174a0172a016ca016aa0168a000060170b0000600040001200090c00006000e00090c00006000c00090c00006000a00000600d2c0090c00072000060045000006,
  0x18ec00000028ac0284c0170b0130b012ab010ab0166b0122a0000700006018ec0025000045008ec0002000cec018ec008ec0002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec,
  0xc0a001320000700006000400092c0000c0170b0166b00a0a001320000700006000400092c0000c0170b0166b0080a00132000070000600130000200484c000060130b0166b0122a000070000600025,
  0x90c000250090c000450090c000450090c013040166b0013200007000060090c000060053000002000060000200006000400092c0000c0170b0166b001320000700006000400092c0000c0170b0166b,
  0x16ab010ab0166b00a6b0000700006008cc000520045000052000120000600060000400006000045000060005300006000450000600045000060004500d0c000060004500d0c00006004700005300025,
  0x90c0124a1242800006006500166b00e6b0000700006008cc00052000200482c0130b0126b00006030ac0086c00006016cb0166b00c6b00c0a0000700006008cc0005200020028ac0284c0282c00006,
  0x650000060011100040008940086c05c2c000150174a0172a016ca016aa0168a000060170b0124a12428000060002000d0c0190c0090c0000600001000060090c0124a12428000060002000d0c0190c,
  0x50c0110c0010c0087000006008ec0124a12428000520002000cec018ec008ec0004500006008ec0124a12428000520004500006008ec0124a12428000520002000cec018ec008ec0124a1242800052,
  0x122a000070000600073000730007300a70010840122a0017200007000060010c000250010c000000150c0010c000000050c0110c0010c000000050c0110c0010c000000050c0110c0010c000000150c,
  0x8ec0004500006008ec0124a12428000520004500006008ec0124a12428000520002000cec018ec008ec0124a124280005200650000060004000060000730007300160000060010c0170b0168b0108a,
  0x10c000250010c000000150c0010c000000050c0110c0010c000000050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c0087000006008ec0124a12428000520002000cec018ec,
  0x8cc0086c0000c000060004000060000730007300113000060010c0170b010aa0122a000070000600073000730007300a70008940088c0086c000150174a0170b016ca010aa0122a001720000700006,
  0x60106a001110001200006000100088c0000000c8c0088c004100086c0000000c6c0186c0086c0000000000000400000200006008cc000520010000100001000010000006000250170a010ea00006,
  0x10cc000cc01c2c00c6a0c6080000600000004cc010cc000cc00e6a0e6080000600000014cc004cc010cc000cc0087000a6a000060108400007000060108a0086a000060007100006000200444c00007,
  0x2500108400a0a0017200007000060108400a0a001320000700006008ec00045008ec00045008ec010840000700006008ec00450000cc00001000cc01c2c00e6a00c6a0e6080c6080000600000004cc,
  0x60000200006018ec000cc0088c0086c000060108400a0a0000700006018ec0108a000060017100080018ec0170b0108a00a0a000070000600045018ec0108400a8b0080a000070000601cec018ec,
  0x1cec020ec018ec0025000e6a0e608000060202c000060108a00a0a0000700006000cc00000004cc010cc000cc00e6a0e6080000600000014cc004cc010cc000cc00a700004000160000060016000160,
  0xc6a0e6080c608000060004001704016ca016aa0000600120008ec000e0008ec00006000c0008ec000a0008ec0045001704016ca016aa0000600040024ec018ec000060004001cec020ec018ec00040,
  0x6000c000006040cc000060170b0108a00c0a00a0a0000700006000a0040cc000060170b0108a00c0a00a0a00007000060009001c2c00e6a00c6a0e6080c608000060006000001000cc01c2c00e6a,
  0x8cc006900010000006040cc000060170b0108a00c0a00a0a0000700006008940100c000150170b0108a0122a00c0a00a0a00007000060000100006040cc000060170b0108a00e0a00c0a00a0a00007,
  0xcc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc008900002001ccc00ccc008cc0002001ccc008cc0002001ccc008cc000020000600ccc,
  0xcc008700088c00006001110000600060000600008000025000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00a900000100006000cc0088c00006000cc00025,
  0x6008ec00025008ec00025008ec00045010aa008ec004500088c0000600111000cc00045000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc,
  0x10c4010aa0000700006008ec000060002000cec018ec008ec00650000140174a0172a0170b010ea016ca010ca010aa00c0a001720000700006017240170b0130b010ea010ca010aa00c0a0013200007,
  0x4cc010cc000cc00a7000100017040150a0130a010ca010aa0142a0122a00c0a0017200007000060088c0000c00006000400002000cec018ec008ec00045010ea00006008ec00025010ea008ec010ea,
  0x130a010ea0168a000060170b000060006500006018ec0000600025018ec000a0018ec0000600250010ca010aa00c0a0000700006000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc,
  0x60006000045000cc000400087405c2c000150000c0150a0130a010ea016aa0168a000060170b0000600120008ec0002500e6b008ec000c0008ec000a0008ec00450008740086c000150000c0150a,
  0x10ea010aa0142a0122a001720000700006017040150a0130a010ea010aa0142a0122a0000700006010e4010aa00e6b0142a0122a00e0a0000700006018cc0000200006018cc002500170a0088c0000c,
  0x100001000010000006000450170a000060088c0000c000060010000100000400004501304010ea010aa0142a001320000700006008cc00025008cc00025008cc00025008cc00450017040150a0130a,
  0x6004500000700006008cc0106b00052000200482c0130b0126b00006030ac0088c00006016cb00c0a0000700006008cc0106b000520002000ccc018cc008cc0106b0005200650000520001200006,
  0x1242800006001200000600d0c0090c000060000100006008cc030ac0086c00c6b000060090c0124a124280000600020028ac0284c0282c0170b016ab010ab00eab00a6b0000600d0c0090c0124a12428,
  0xe6080000600000014ec004ec010ec000ec00a7000a6a000060108400007000060108a0086a00006000710000600111008cc000400087405c2c000150174a0172a016ca016aa0168a000060170b0124a,
  0xe6080c608000060000100006000ec01c2c00e6a00c6a0e6080c60800006000250126a00e6a0e608000060202c000060108a00006000ec0108a00a0a000070000600000004ec010ec000ec0126a00e6a,
  0xe6080c6080000600000004ec010ec000ec01c2c0126a00c6a0c6080000600000004ec010ec000ec0126a00e6a0e6080000600000014ec004ec010ec000ec0087000001000ec01c2c0126a00e6a00c6a,
  0x12428001720005200006010840122a00a0a0017200007000060124a1242800172000520000600050000ec00001000ec01c2c0126a00e6a00c6a0e6080c608000060000100006000ec01c2c00e6a00c6a,
  0xc6a0e6080c6080000600060000400108400a0a001720000700006010840122a00a0a0017200007000060124a12428001720005200006010840122a00c0a00a0a0017200007000060092c0086c0124a,
  0x60000600004000001000060124a124280005200120008ec0000100006008ec0124a12428000520000100006008ec0124a12428000520000100006008ec0124a12428000520045001c2c0126a00e6a,
  0x170a010ea008cc0088c0000c000060010000100000450170a0088c0000c0000600040000450004500045000060004500050010ea008cc0088c000060011100006008cc0088c00006001110000600060,
  0x14ac004ac010ac000ac00a7000c8c0088c00000000400002000ccc018cc008cc0106b000520010000100001000010000006000250170a010ea00006008cc0088c0000c0000600100001000010000045,
  0x10ac000ac0087000025000ac000200484c00c0a0000700006000ac000200484c0482c000060172b0130b0126b0122a00c0a0000700006000ac00000004ac010ac000ac00000004ac010ac000ac00000,
  0x8cc00025008cc0045000006001711242800131000ac00025000ac000200484c00c0a0000700006000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac,
  0x168a0128b0126b0000700006008cc000060002000ccc018cc008cc0065000173000060086c0172b0130b016ca0168a0128b0126b00c0a00172000070000600025008cc00145008cc00025008cc00025,
  0x1600016000006017240170a0130b016ca016aa0126b00c0a001720000700006000ac0088c0086c00006000400002000ccc018cc008cc00045008cc00025008cc00160000060172b0130b016cb012cb,
  0x6000120001200012001304012ea00c0a0017200007000060088c000060004500006000450000600045000060002004c4c0484c0172b00c0a00007000060126a001600000600160
]
private def s7 : State := State.mk 4 2659105028696496138202232551739969786 11168068778072053704175407764554352198201093 14059326744395316431 2818864 1294286262 58902371766 4503737066325120 2048 158456334473261640926379638784 0 17039376 0 [(1, 8, 4), (1, 6, 1)]
private def w7 : List Nat := [
  0x122a0000700006000720e609000f60006c000000046c0106c0006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c0087000072000320000600018000320000600030,
  0x80a000070000601c8c0188c000000188c002100106a0011100a6a0000600071000060005100006000510086a00006000710000600051000e00484c0130b000070000600136000200484c000060130b,
  0xe6b000060484c0130b012ab010ab0128b0108b00a8b0106a00a0a0080a00007000060188c000740444c0484c0204c0000c0152a0170a0150a010ca000060130b012ab010ab0128b0108b00a8b00a0a,
  0x6008ac00000008ac004100188c00100000060504c0152b0150b0130b014ab012ab010ab0148b0128b0108b00a8b0106a00a0a0080a00007000060188c000740444c0204c0000c0170a0150a010ca,
  0x10ab0128b0108b00a8b0106a00c0a00a0a0080a000070000600cac008ac000740444c0484c0204c0000c0152a0170a0150a016ca010ca000060130b012ab010ab0128b0108b00a8b00a0a0080a00007,
  0x1c8c00c8c0188c0088c00610000000000000cac018ac008ac0000000cac018ac008ac0000001cac008ac0000001cac00cac018ac008ac006100000100cac008ac00001000060484c0130b012ab,
  0x174a0152a0170a0150a010ca000060130b012ab010ab0128b0108b00a8b00a0a0080a0000700006008ac00000008ac004100088c0000000c8c0188c0088c0000000c8c0188c0088c0000001c8c0088c,
  0x12ab0108a00a0a000070000600000000000000100cac008ac00001000060484c0130b012ab010ab0128b0108b00a8b0106a00c0a00a0a0080a000070000600cac008ac000740444c0484c0204c0000c,
  0x12ab0128b00a8b00a0a0080a00007000060188c01304010ca012ab0128b00a8b0142a00a0a0080a0007200007000060188c000000188c00210000060000c00006010e4012ca00e6b000060204c0130b,
  0xa8b00c0a00a0a0080a000070000600c8c0088c000140170a0150a010ea012ab0128b00a8b00c0a00a0a0080a00007000060088c00072000000088c00410000010188c00001000060188c01304010ca,
  0xa0a0080a00007000060188c000000188c0021001c2c00c6a0c60800006001000010000100001000000600000000250088c0000100c8c0088c0016000006008950484c000150150a0130a012ab0128b,
  0xc0a00a0a0080a00007000060188c00001000060130b0106a00072000060204c00e6b000060484c0128b00c0a00a0a0080a00007000060188c00001000060484c0204c000060130b0128b0108b00c0a,
  0xc8c0088c0000000025008ac0000000cac018ac008ac0000000cac018ac008ac0000001cac00cac018ac008ac006100088c000000088c00410000250188c00001000060504c0152b0130b0148b0128b,
  0x88c00001000060504c0152b0130b0148b0128b00c0a00a0a0080a00072000070000600c8c0088c00001000060130b0106a00072000060204c00e6b000060484c0128b00c0a00a0a0080a0000700006,
  0x130b0128b0108b0106a00e0a0080a00007000060188c000e00484c0204c000060130b0128b0108b00e0a00a0a0080a000070000601c8c0188c000000188c002100146a0106a00e6a000060000000025,
  0x8ac000010000600cac008ac0000100006008ac00000008ac004100188c000e0000060504c0152b0150b0130b0148b0128b0108b0106a00e0a00a0a0080a000070000601c8c0188c000e0000060484c,
  0x128b0108b00e0a0080a00007000060088c000000088c00410000000000001cac00cac018ac008ac0000000cac018ac008ac0000001cac008ac0000001cac00cac018ac008ac00610000010000600cac,
  0x150b0130b0148b0128b0108b0106a00e0a00c0a0080a000070000600c8c0088c000e0000060484c0130b0128b0108b0106a00e0a00c0a0080a000070000600c8c0088c000e00484c0204c000060130b,
  0x188c002100144a1442800006000600006000000000000000001cac00cac018ac008ac0000000cac018ac008ac0000001cac008ac0000001cac00cac018ac008ac006100088c000e0000060504c0152b,
  0xe6b000060484c0128b0080a00007000060188c0000001c8c0388c018950188c0000c0170a0150a010ca010aa00e6b000060484c0204c000060130b0128b0108b0080a00007000060188c0000001c8c,
  0x8cc010640007200006008cc00000008cc004100000100006020cc000a00188c0006c000150172a0130a012ca012aa00006020cc0146a000720000601064000720000600000020cc00010000720204c,
  0xc8c0188c0088c00610000450188c000200388c0006c04c4c0204c0172a012ca012aa00e6b000060504c0152b0130b0148b0128b0080a00007000060188c0000000001008cc01464000720000600ccc,
  0x6008b50484c0130b0128b0108b00c0a0080a000070000600cac008ac00060020cc0484c0204c000060128b0080a000070000600072000e0008ac00e6a0007200000008ac004500088c0000001c8c,
  0x450088c0000000c8c0188c0088c0000000c8c0188c0088c0004000045008ac0002000cac018ac008ac000010000601c2c0146a00c6a00a6a0c6080007200006008ac0065000045008ac00001,
  0xe6a000720000000cac008ac004500088c00001000060006c0172a0152a012ca012aa000060204c000060130b0128b0080a0000700006000720088c0000001c8c00c8c0188c0088c006500164a00006,
  0xe6b0080a00072000070000600210018ac0000001cac018ac002500004500cac008ac010e4010ca010aa00e6b00072000060484c0130b0128b0108b00c0a0080a000070000600cac008ac000e0008ac,
  0x8cc0007300006018ac0128b00e6b0080a0000700006000720041000025018cc0000100006018cc000e0000060484c0130b0128b0108b00e6b0080a0000700006018cc00073000060130b0128b0108b,
  0x130b0148b0128b0108b0080a0000700006018ac010e4010ca010aa00e6b00072000060484c0130b0128b0108b0080a0000700006018ac0000000025008cc000010000600ccc008cc000020000600ccc,
  0xa0a0080a000070000601c8c00e6a00072000e000cac01c8c00e6a00072004700188c0000001c8c0188c002500002000c8c0188c0088c0002000c8c0188c0088c0004000100000060504c0152b0150b,
  0xc0170a0150a010ca010aa00006038ac0130b0128b00a0a0080a000070000601c8c00e6a00072000200204c000060130b0128b0080a0000700006000200204c012cb00006038ac0130b0128b00c0a,
  0x80a00007000060188c000a0018950188c0000c0152a0170a0150a010ca010aa00e6b000060484c0204c000060130b0128b0108b0080a00007000060188c00060000e000cac01c8c00e6a0007200014,
  0x18cc0204c0130b000720000600210000a00188c0006c0152a0130a012ca012aa00006020cc0000100006020cc0146a0007201064000720000600000020cc00010000720204c00e6b000060484c0128b,
  0x60188c000000188c002100144a144280000600051000060004000001000060504c0152b0130b0148b0128b0080a00007000060188c0000000025018cc0014000006038cc018cc0000001ccc038cc,
  0x20cc00010000720204c00e6b000060484c0128b0080a00007000060188c0000001c8c0388c018950188c0000c0170a0150a010ca010aa00e6b000060484c0204c000060130b0128b0108b0080a00007,
  0x8cc0000000ccc008cc00410000a00188c000150152a0130a012ca012aa00006020cc000a00188c0006c000150172a0130a012ca012aa00006020cc0146a000720000601064000720000600000024cc,
  0x450188c000200388c0006c04c4c0204c0172a012ca012aa00e6b000060504c0152b0130b0148b0128b0080a00007000060188c0000000001008cc01464000720000600ccc008cc010640007200006,
  0x10e4010ca010aa00e6b00072000060484c0130b0128b0108b0080a0000700006018ac0011300072000060130b0128b0108b0080a000720000700006002500088c0000001c8c00c8c0188c0088c00610,
  0x1c8c0188c002500164a0000600000000450088c0000000c8c0188c0088c0000000c8c0188c0088c0004000045008ac0002000cac018ac008ac000010146a00e6a00a6a00006008ac0065000045018ac,
  0xe6b000060484c0128b0080a00007000060188c0004001c8c0388c018950188c0000c0152a0170a0150a010ca010aa00e6b000060484c0204c000060130b0128b0108b0080a00007000060188c00000,
  0x130b000720000600210000a00188c0006c0152a0130a012ca012aa00006020cc000a00188c0172a0130a012ca012aa00006020cc0146a0007201064000720000600000024cc020cc00010000720204c,
  0x88c00650000200388c04c4c0204c0172a012ca012aa00e6b000060504c0152b0130b0148b0128b0080a00007000060188c0000000025018cc0014000006038cc018cc0000001ccc038cc018cc0204c,
  0x6018ac00073000060484c012cb0128b00c8b00c0a0080a0000700006018ac00001000060130b012cb010cb0128b0108b00c8b00c0a0080a0000700006018ac002100088c0000001c8c00c8c0188c,
  0x25008ac0000000cac018ac008ac0000000cac018ac008ac000010146a00e6a00a6a00006008ac0061000025018ac00120000060504c0152b0130b014cb012cb0148b0128b00c8b00c0a0080a00007,
  0x10cb0128b0108b00c8b00c6b00c0a0080a0000700006018cc00100000060130b012cb010cb0128b0108b00c8b00c6b00c0a0080a00072000070000600210008ac0000000cac008ac004500088c00000,
  0x484c0130b012cb010cb0128b0108b00c8b00c6b00c0a0080a000070000600ccc008cc00c640080a0c608000720000700006000720041000025018cc0000100006018cc00100000060484c0130b012cb,
  0x88c0002000c8c0188c0088c000400004500cac008ac010e4010ca010aa00e6b00072000060484c0130b0128b0108b0080a000070000600cac008ac0000000025008cc0000100ccc008cc0010000006,
  0xe6b000060484c0128b0080a00007000060188c00001000060484c0204c000060130b0128b0108b0080a00007000060188c0000001c8c0188c002100164a0144a1442800006000400002000c8c0188c,
  0x70000600cac008ac00045008ac0000000cac008ac004100188c000200388c04c4c0204c0172a012ca012aa00e6b000060504c0152b0130b0148b0128b0080a00007000060188c00045000720204c,
  0x1c8c00c8c0188c0088c00610000000000000cac018ac008ac0000000cac018ac008ac00045008ac0000001cac00cac018ac008ac006100002500cac008ac00001000060484c0128b00c0a0080a,
  0xc8c0188c0088c0000000c8c0188c0088c0000000045008ac0004500cac008ac0000100006008b50484c0130b0128b0108b00c0a0080a000070000600cac008ac0000000cac008ac004100088c,
  0x188c0021001c2c0146a0106a00e6a00c6a0c608000060004000000000000002500cac008ac00001000060484c0128b00c0a0080a000070000600cac008ac00045008ac0000000cac008ac004100088c,
  0x130b0106a00e0a00c0a00a0a0080a00007000060188c000e00484c0130b0106a00e0a00c0a00a0a0080a00007000060188c000e00484c000060130b00e0a00c0a00a0a0080a00007000060188c00000,
  0x484c0130b0106a00e0a00c0a00a0a0080a000070000600c8c0088c000e00484c000060130b00e0a00c0a00a0a0080a00007000060088c0000000c8c0088c00410000010188c000e00504c0152b0150b,
  0x130b012ab00007000060188c000000188c0025000006000510000600060000600006000000000010088c000e00504c0152b0150b0130b0106a00e0a00c0a00a0a0080a000070000600c8c0088c000e0,
  0x146a00c6a00a6a0086a0c60800072000060388c00e6b000060484c000060130b00007000060188c012840108b00a8b0146a0106a00c6a0086a0c60800072000060388c0484c0284c00e6b000060284c,
  0x6008cc0000001ccc00ccc018cc008cc0061000045018cc0014000006038cc018cc0000001ccc038cc018cc0484c0130b000720000600210000720188c00e6b000060484c00007000060188c01084,
  0x650000450188c0144a144280000600001000060388c0504c0484c00e6b000060504c0152b0130b00007000060188c0164a000060000000045008cc0000000ccc018cc008cc0000000ccc018cc00073,
  0x10ab00a6b00c0a0000700006018cc00073000060130b012ab010ab00a6b00c0a0007200007000060021000cac008ac00000008ac004500088c0002000c8c0188c0088c0000001c8c00c8c0188c0088c,
  0xc0a0000700006008cc00a6400c0a000720000700006000720041000025018cc00100000060504c0152b0150b0130b014ab012ab010ab00a6b00c0a0000700006018cc00073000060484c0130b012ab,
  0x14428000060004500cac008ac0164a000060007300006010eb00e6b00072000060484c0130b00c0a000070000600cac008ac0000000025008cc00045008cc00073000060484c0130b012ab010ab00a6b,
  0x12ab00007000060188c0000001c8c0188c002500164a0144a144280000600040000450088c0144a14428000060002000c8c0188c0088c0164a000060002000c8c0188c0088c0004000045008ac0144a,
  0x700006018ac000e00484c00e6b0000700006018ac00073000060130b00e6b0000700006018ac002100188c00001000060172a0152a012ca0128a00072000060484c0284c00e6b000060284c0130b,
  0x25008ac00001000060152b0150b0130b0146b00e6b00c0a000070000600cac008ac000020000600cac008ac00145008ac0000000cac008ac0041000025018ac000e00504c0152b0130b00e6b,
  0x2000c8c0188c0088c0000001c8c00c8c0188c0088c0065000045000720188c00e6b000060484c00007000060188c000250000601c8c000720007200e6b000060484c000060130b00007000060188c,
  0x6018ac0000100006018ac010eb00e6b00072000060484c0130b0000700006018ac000e00484c00e6a00072000060130b000720000700006002100088c00045000060130b0000700006000720088c,
  0xc6a00a6a0086a0c6080007200006010eb00e6b000060484c000060000700006000720000000cac008ac0041000045018ac010e4010ca010aa0108a00e6b00072000060504c0152b0150b0130b00007,
  0x188c002500164a0144a144280000600040000400002000c8c0188c0088c0000000045008ac0004500cac008ac0000100006008b50484c0130b00c0a000070000600cac008ac01014000150128b0146a,
  0x10840146a00c6a00a6a0086a0c60800072000060388c00e6b000060484c000060130b00007000060188c00001000060388c0484c0284c00e6b000060284c0130b012ab00007000060188c0000001c8c,
  0x10640007200006008cc0000000ccc008cc0041000025018cc0014000006038cc018cc000060000001ccc038cc018cc0484c0130b000720000600210000720188c00e6b000060484c00007000060188c,
  0x6018b50130b012cb010cb00c0a0000700006018ac002100088c0002000c8c0188c0088c0000001c8c00c8c0188c0088c006500000000025008cc01464000720000600ccc008cc000450000600ccc,
  0x20000600cac008ac00045008ac0000000cac008ac0041000025018ac00001000060504c0152b0130b014cb012cb00c0a0000700006018ac00073000060484c012cb00c0a0000700006018ac00073,
  0x484c0130b0000700006018ac000e00484c00e6a00072000060130b000720000700006002100088c0000000025008ac00001000060152b0150b0130b014cb012cb0146b00072000070000600cac008ac,
  0x484c000060000700006000720000000cac008ac0041000045018ac010e4010ca010aa0108a00e6b00072000060504c0152b0150b0130b0000700006018ac0007300006018ac010eb00e6b0007200006,
  0x8ac0004500cac008ac000140172a0170b010eb00e6b0007200006008b50484c0130b00c0a000070000600cac008ac01014000150128b0146a00c6a00a6a0086a0c6080007200006010eb00e6b00006,
  0x60007100006000510006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c00870000720003200006000600004000040000400002000c8c0188c0088c0000000045,
  0xc6a0c6080007200006004700088c0000001c8c00c8c0188c0088c00610000200006c04c4c0204c0172a0152a012ea012ca012aa0164b15228000060484c0130b0128b0080a0000700006001360086a,
  0xc010ea00006012ab0128b00a8b00c0a00a0a0080a00007000060166a0146a00a6a000720000600060020cc0484c0204c000060128b0166a00c0a00a0a0080a000070000600cac01c2c0166a0146a,
  0x6018cc000140000c0150a010ea010ca010aa0164b000060484c0130b0128b0108b0080a0000700006018cc0000001ccc018cc00210000060166a000720006004ccc020cc0088c0484c0204c0442c,
  0x600ccc008cc0000000ccc008cc004100010000006058ac0130b0128b0108b00a0a0080a000070000601ccc018cc001000000601ccc0504c0152b0150b0130b0148b0128b0108b0080a0007200007,
  0x152b0150b0130b0148b0128b0108b0146b0142a00c0a0080a000070000600001018ec0025000ccc008cc000140000c0150a010ea010ca010aa0164b000060484c0130b0128b0108b00c0a0080a00007,
  0x6008ec00025008ec00025008ec00450000010000601cec018ec001000000601cec0504c0152b0150b0130b0148b0128b0108b00c0a0080a000720000700006000130000700006018ec0010000006,
  0x600cac01c2c0166a00c6a00a6a0c60800072000060000000160008cc0004000160008ec0010000006008f50484c0152b0150b0130b0148b0128b0108b0146b0142a00c0a0080a001320001200007,
  0x12ab0128b00a8b00c0a00a0a0080a000070000601c2c0146a00c6a00a6a0c60800072000060006004ccc020cc0088c0484c0204c0000c010ea00006012ab0128b00a8b0166a00c0a00a0a0080a00007,
  0x12ea012ca012aa000060204c000060130b0128b0080a0000700006000720088c0000000c8c0188c0088c0000000c8c0188c0088c000600006004ccc020cc0088c0484c0204c0000c0170a010ea00006,
  0x80a00007000060188c000a0018950188c0000c0152a0150a010ea010ca010aa000060484c0204c000060130b0128b0108b0080a00007000060188c0000001c8c0188c0021000001000060006c0152a,
  0x60504c0152b0130b0148b0128b0080a00007000060188c00000000a00188c0130a012ea012ca012aa00006020ac00000020ac0188c0106b0000600000024ac020ac000100204c000060484c0128b,
  0x166a00072000200204c012cb00006058ac0130b0128b00c0a00a0a0080a000070000601c8c0166a000720016000cac01c8c0166a00072004700188c000200006c04c4c0204c0172a012ea012ca012aa,
  0xc608000060000000060000200204c000060130b0128b0080a00007000060016000cac01c8c0166a00072000140000c0150a010ea010ca010aa00006058ac0130b0128b00a0a0080a000070000601c8c,
  0x1c8c0188c0000001c8c0188c002100000001c8c0088c0000001c8c00c8c0188c0088c0000000c8c0188c0088c0000001c8c0088c0000001c8c00c8c0188c0088c0061001c2c0166a0146a0106a00c6a,
  0x8ac0000000cac008ac0142a00012004100484c0164b000060484c0130b0106a00c0a00a0a0080a00007000060188c000250164b000060484c000060130b0122a00c0a00a0a0080a0000700006,
  0x106a0122a00c0a00a0a0080a000070000601c8c0188c00001000060504c0152b0150b0130b0106a0122a00c0a00a0a0080a000070000601c8c0188c0000000160008ac001400000600cac008ac00012,
  0x12ab010ab0122a0000700006018ac0000001cac018ac002500088c0000001c8c00c8c0188c0088c006100144a14428000060005100006000510000600060000600006000000000200484c000060130b,
  0x72000060484c00072000060484c0130b0000700006018ac00113000060484c0166a00072000060130b0122a000720000700006000140000c0170a0150a010ea010ca0108a00072000060284c0130b,
  0x188c0088c00040000010000601c2c0146a00c6a00a6a0086a0c6080007200006008ac0002000cac018ac008ac0002000cac018ac008ac0065000045018ac000140150a010ea010ca010aa0108a0166a,
  0x6018ac00073000060484c0130b0106b0000700006018ac0000001cac018ac002100088c000000088c0041000045000060130b0122a0000700006000720088c0000000c8c0188c0088c0000000c8c,
  0x146b0122a00c0a0000700006018ac0000001cac018ac0021000c8c0088c000450484c00c0a000070000600c8c0088c0000000045018ac0007300012000060504c0152b0150b0130b0106b0122a00007,
  0x60188c0000001c8c0188c002500164a0000600000001600088c0166a000720000000025018ac00073000060484c0152b0150b0146b00c0a0000700006018ac0007300012000060152b0150b0130b,
  0x72000060588c0166b000060484c000060130b0122a00007000060188c012840108b00a8b0146a0106a00c6a0086a0c60800072000060588c0484c0284c0166b000060284c0130b012ab0122a00007,
  0xccc010640007200006008cc00000008cc0041000140018cc0000001ccc018cc0484c0130b000720000600210000720188c0166b000060484c00007000060188c010840146a00c6a00a6a0086a0c608,
  0x2000c8c0188c0088c0000001c8c00c8c0188c0088c0065000001000060588c0504c0484c0166b000060504c0152b0130b0122a00007000060188c0000001464000720000600ccc008cc0004500006,
  0x60484c0130b00c0a000070000600cac008ac000010000601c2c0128b0146a00c6a00a6a0086a0c60800072000060170b0166b000060484c000060122a00007000060007200000008ac004100088c,
  0x1c2c0146a00c6a00a6a0086a0164a0c6080007200006008ac0000000cac018ac008ac0000000cac018ac008ac0061000160008ac0166a16648000720004500cac008ac00073000060170b0166b00072,
  0x1c8c00072000720166b000060484c000060130b0122a00007000060188c0000001c8c0188c002100164a0144a1442800006000400002000c8c0188c0088c0002000c8c0188c0088c000000000100006,
  0x4100188c0000100006012ea012ca012aa0128a00072000060504c0484c0166b000060504c0152b0130b0122a00007000060188c00045000720188c0166b000060484c00007000060188c0002500006,
  0xcac018ac008ac0000000cac018ac008ac00045008ac0000001cac00cac018ac008ac006100002500cac008ac001600484c0166b0164a00c0a000070000600cac008ac00145008ac0000000cac008ac,
  0x4500cac008ac000e0000060088c00075000150170b0166b00072000060484c0130b00c0a000070000600cac008ac0000000cac008ac004100088c0000001c8c00c8c0188c0088c006100000000000,
  0x1c8c0188c002100164a0144a1442800006000400000000045000060130b0122a00007000060164a000720088c0000000c8c0188c0088c0000000c8c0188c0088c0000000160008ac0166a1664800072,
  0x60504c0152b0130b0122a00007000060188c00045000720188c0166b000060484c00007000060188c000250000601c8c00072000720166b000060484c000060130b0122a00007000060188c00000,
  0x8ac006100002500cac008ac001600484c0166b0164a00c0a000070000600cac008ac00145008ac0000000cac008ac004100188c0000100006012ea012ca012aa0128a00072000060504c0484c0166b,
  0x130b00c0a000070000600cac008ac0000000cac008ac004100088c0000001c8c00c8c0188c0088c00610000000000000cac018ac008ac0000000cac018ac008ac00045008ac0000001cac00cac018ac,
  0x60130b0122a00007000060164a000720088c0000000c8c0188c0088c0000000c8c0188c0088c0000000160008ac0166a16648000720004500cac008ac01014000150170b0166b00072000060484c,
  0x60188c00160000060484c0128b0080a00007000060188c000200204c000060108b0080a00007000060188c0000001c8c0188c002100086a000060007100006000510006c00040000400000000045,
  0x60484c0130b0128b0108b0080a0000700006018ac000200204c000060108b0080a00072000070000600045018ac002500088c0000001c8c00c8c0188c0088c00610000200204c000060080a00007,
  0x200204c00072000060108b0080a0000700006008ac0002000cac018ac008ac00045008ac000450146a0126a00a6a00006008ac00650000200204c00072000060108b0080a0000700006018ac00160,
  0x70000601ccc018cc0000001ccc018cc002100000600072000060007001c2c0146a0126a0106a00c6a0c6080000600000000200204c000060080a00007000060088c0000000c8c0188c0088c00040,
  0x8cc000800408c00c0a00a0a0080a0000700006008cc0000000ccc008cc00410000800408c000060106a00c0a00a0a0080a0000700006018cc000010000601ccc018cc000800408c00c0a00a0a0080a,
  0x60188c0000001c8c0188c002100086a00006000710124a1242800006000510000600051000060006000060000600000000000008cc0170b0106a00c0a00a0a0080a0000700006000010000600ccc,
  0x188c0088c00610000200204c000060080a00007000060188c00160000060504c0148b0080a00007000060188c00160000060484c0128b0080a00007000060188c000200204c000060108b0080a00007,
  0x80a00007000060088c0000000c8c0188c0088c0000000c8c0188c0088c0000000000008ac0108b0080a00007000060002500cac008ac0004500cac008ac00000008ac004100088c0000001c8c00c8c,
  0x140018ac00120018ac00000018ac002100088c000060122a00c0a00a0a0080a00007000060088c000000088c004100106a0007101c2c00c6a0c608000060007100a6a0000600000000200204c00006,
  0xc0a00a0a0080a0000700006000010000600c8c0088c000010000600c8c0088c0000000000008ac0000000cac018ac008ac0000000cac018ac008ac0000001cac00cac018ac008ac0061000000018ac,
  0x210000060106a0122a00c0a00a0a0080a00007000060088c0000000c8c0188c0088c0000000c8c0188c0088c0000001c8c0088c0000001c8c00c8c0188c0088c00610000000088c0170b0106a0122a,
  0x10000601c8c0188c00001000060080a00072000060122a00c0a00a0a0080a0007200007000060188c000000188c0021000006000000000000140018ac00120018ac0000001cac018ac00000018ac,
  0x7200006008ac0000001cac00cac018ac008ac006100014000cac008ac0012000cac008ac00100008ac0007200000008ac004100122a00c0a00a0a0080a00007000060188c000010000601c8c0188c,
  0x8ec006100088c000060122a00c0a00a0a0080a0007200007000060088c00072000000088c00410000000000001cac00cac018ac008ac0000001cac00cac018ac008ac00160000060080a000720188c,
  0x88c0122a00c0a00a0a0080a0000700006000010000600c8c0088c000010000600c8c0088c0000000000008ec0000001cec00cec018ec008ec0000001cec00cec018ec008ec0000001cec00cec018ec,
  0x8ac0061000000018ac001400000601cac018ac001200000601cac018ac00000018ac002100088c000060122a00a0a00007000060088c000000088c004100146a0126a0106a00006000600000000000,
  0x600c8c0088c00160000060484c0170b0130b0106a00c0a00a0a000070000600c8c0088c0000000000008ac0000001cac00cac018ac008ac0000001cac00cac018ac008ac0000001cac00cac018ac,
  0xa0a00007000060088c0000001c8c00c8c0188c0088c0000001c8c00c8c0188c0088c0000001c8c0088c0000001c8c00c8c0188c0088c00610000000088c0170b0106a0122a00a0a000070000600001,
  0x88c000000088c0041001c2c0146a0126a0106a00c6a0c6080000600060000600000000000001400000601cac018ac001200000601cac018ac0000001cac018ac00000018ac00210000060106a0122a,
  0x18ac008ac0000001cac00cac018ac008ac0000001cac00cac018ac008ac0061000000018ac0014001cac018ac0012001cac018ac00000018ac002100088c000060122a00c0a00a0a0080a0000700006,
  0x1c8c0088c0000001c8c00c8c0188c0088c00610000000088c0170b0106a0122a00c0a00a0a0080a0000700006000010000600c8c0088c000010000600c8c0088c0000000000008ac0000001cac00cac,
  0x14001cac018ac0012001cac018ac0000001cac018ac00000018ac00210000060106a0122a00c0a00a0a0080a00007000060088c0000001c8c00c8c0188c0088c0000001c8c00c8c0188c0088c00000,
  0x106a000060002501c2c00c6a0c608000060007100a6a0000600160000060244c0204c0168a00007000060086a000060007100006001710144a0124a1442812428000060006000060000600000000000,
  0xc8c0088c00410000200244c0204c00072000060108b0106a0142a0122a00a0a0080a00007000060188c000010000601c8c0188c000010000601c8c0188c0000001c8c0188c002100146a0126a,
  0x106a0142a0122a00a0a0000700006000010000600c8c0088c0000000000008ac0000001cac00cac018ac008ac0000001cac00cac018ac008ac006100088c000060142a0122a00a0a00007000060088c,
  0x16e4010ea0189500075016ca00006016ca00007000060188c0000001c8c0188c0021000006001710000600060000600000101c2c0146a0126a0106a00c6a0c608000060006000000000000088c0170b,
  0x45016ca00c0a00007000060088c0000000c8c0188c0088c000450088c0000001c8c00c8c0188c0088c0061000045016ca00a0a00007000060188c00160000060484c016ca00007000060188c,
  0x600160000060244c0204c0168a00007000060086a000060007100006001710144a0124a1442812428000060016000006001600016000006000450000600006001600000600160000450000600006,
  0x60108b0106a0142a0122a00a0a0080a00007000060188c000010000601c8c0188c000010000601c8c0188c000000188c002100146a0126a0106a000060002501c2c00c6a0c608000060007100a6a,
  0xc8c0088c0000000000008ac0000001cac00cac018ac008ac0000001cac00cac018ac008ac006100088c000060142a0122a00a0a00007000060088c0000000c8c0088c00410000200244c0204c00072,
  0x60188c0000001c8c0188c0021000006001710000600060000600000101c2c0146a0126a0106a00c6a0c608000060006000000000000088c0170b0106a0142a0122a00a0a00007000060000100006,
  0x88c0000000c8c0188c0088c000450088c0000001c8c00c8c0188c0088c0061000045016ca00a0a00007000060188c00160000060484c016ca00007000060188c0107400075016ca00006016ca00007,
  0x20000600004000160000060016000160000060004500006000060016000006001600004500006000060000000045016ca00c0a0000700006
]
private def s8 : State := State.mk 4 2659105028696496138202232551739969786 11168068778072053704175407764554352198201093 14059326606956362959 2818864 1294286262 58902371766 4503599627371520 0 158456325028528675187088949248 0 16777224 0 [(1, 8, 4)]
private def w8 : List Nat := [
  0x444c00a0a0080a000070000601c6c0186c000000186c002100106a001110000600051000060005100006000510003200006000300002c000000042c0102c0002c000000142c0042c0102c0002c00a30,
  0x88c004100086c0000000c6c0186c0086c0000001c6c0086c0000001c6c00c6c0186c0086c00610000200444c000060170b0106a00007000060186c000200484c0130b0106a00007000060186c00020,
  0x2002c4c0284c010aa0108a00007000060011100a6a00006000200244c0204c0108a00007000060086a00006000710000600000000000004500c8c0088c000200444c0170b00007000060088c00000,
  0x2c0174a0172a0170a016ea016ca00006016ab0108a00a0a00007000060006c000450006c000000146c0046c0106c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c0087000006,
  0x450006c0002002c4c0284c00006010ca0108a00a0a00007000060006c000000146c0046c0106c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c00a70000200006c02c4c0284c,
  0x60108a00007000060006c000000146c0046c0106c0006c000000146c0046c0106c0006c008700146a00006000710126a000060007100e6a0e608000060007100c6a0c60800006001000010000060,
  0x204c0108a000060029000140000060102c000350100c000150170b0108a00006000140174a0172a016ea016aa000060170b0108a00006000140174a0172a016ea016ca000060170b0108a0000600090,
  0x172a016ea016ca016aa000060170b0108a000060088c0008000c8c0088c000c00088c000060008000c8c0088c01084000720000600490000200204c0108a000060002001c8c0204c0108a0000600020,
  0x108c0008c000000148c0048c0108c0008c00890000140174a0172a016ea016ca016aa000060170b0108a000060088c0002001c8c00c8c0088c0002001c8c0088c0008000c8c0088c00690000140174a,
  0xa70000600108400072000060007300006000000148c0048c0108c0008c000720000600a7000080000720000600073000060047000140000060008c0102c000350100c0001500006000000148c0048c,
  0xc8c0088c00690000730008000c8c0088c000c00088c0000600073000600088c0170b000720000600490000060108a00007000060006c000000146c0046c0106c0006c000000146c0046c0106c0006c,
  0x186c002100166a00060000600008000072000060008000c8c0170b000720000600470000140174a0172a016ea016ca016aa000060170b000060088c0002001c8c00c8c0088c0002001c8c0088c00080,
  0xc8c0188c0088c006100086c000000086c004100002005c4c0168b0108a00a0a0080a000070000601c6c0186c00001000060186c000010000601c6c0186c010840166a0080a00007000060186c00000,
  0x126a0000600060000000002005c4c0108a00007000060086c0000100c6c0086c000010000600c6c0086c000000000001c8c0088c0000000c8c0188c0088c0000001c8c00c8c0188c0088c0000001c8c,
  0x46c0106c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c00a70000000146c0046c0106c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c008700166a0146a,
  0x186c000000186c002100106a001110124a12428000060010000100000450170a000060002c0000c00006000600006000060000600002005c4c000060170b0108a0166a00007000060006c000000146c,
  0x186c0086c00610000200444c000060170b0106a00007000060186c000200504c0150b0106a00007000060186c000200484c0130b0106a00007000060186c000200444c00a0a0080a000070000601c6c,
  0x170b0150b0106a00007000060188c000200444c0170b0122a00a0a0080a000070000601c8c0188c002500086c0000000c6c0186c0086c0000000c6c0186c0086c0000001c6c0086c0000001c6c00c6c,
  0x46c0106c0006c000000146c0046c0106c0006c008700000600000000400002000c8c0188c0088c0002001c8c0088c000450088c00650000200444c000060170b0106a0000700006000200504c0174b,
  0x100c000150174a0172a016ea016ca000060170b0108a0000600090000060108a00007000060006c000450006c000000146c0006c000000046c0106c0006c000000146c0046c0106c0006c000000146c,
  0x8005c8c0408c0002c0100c000150174a0172a016ca016aa000060170b0108a000060008005c8c0408c0002c0100c000150174a0172a016ea016aa000060170b0108a000060008005c8c0408c0002c,
  0x204c0108a00006002900008005c8c0408c0002c0100c000150172a016ea016ca016aa000060170b0108a000060008005c8c0408c0002c0100c000150174a016ea016ca016aa000060170b0108a00006,
  0xa6a0e608000060088c016cb00c6b000060088c000060008000c8c0088c000200204c0108a000060088c0000600490000200204c0108a00006000200204c0108a00006000200204c0108a0000600020,
  0x150174a0172a016ea016ca016aa000060170b0108a000060088c0008000c8c0088c0008000c8c0088c00001000060088c016eb00e6b000060088c00006016a4010ab00cab0108a0146a0126a00e6a,
  0xc608000060088c0000600140000060088c0102c000350100c00015016cb016ab00cab0146a0126a00e6a00a6a0e608000060088c00006000800000600c8c0088c0069000140000060088c0002c0100c,
  0x174a0172a016ea016ca016aa000060170b0108a000060088c000800000600c8c0088c000800000600c8c0088c000e0000060088c0102c000350100c00015016eb016ab00eab0146a0126a00c6a00a6a,
  0x48c0108c0008c0000600a90000450150b0008c000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c0089000140000060088c0002c0100c00015,
  0x146c0046c0106c0006c000000146c0046c0106c0006c00a7000080000450008c000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c000000148c,
  0x600045000060408c001200408c00006000450408c00006000450408c00006000a00408c0000600090000060108a00007000060006c000000046c0106c0006c000000146c0046c0106c0006c00000,
  0x60088c0008000c8c0088c0008000c8c0088c0000100006016ea014ea012ea00eaa00006010eb000060088c0000600045010cb000060088c000060008000c8c0088c00690000800408c0000c0166b,
  0x200504c0002c0150b000060008c000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00890000140174a0172a016ea016ca016aa000060170b,
  0x46c0106c0006c008700144a0124a1442812428000060010000100001000010000006000450170a000060002c0000c0000600060000450006c000000146c0006c00080000800008c0170b0166b00006,
  0xa70001000010000100000060002c0170a0150a0130a0000600045000060108a00006000200444c000060170b0106a0011100007000060006c000000146c0006c000000046c0106c0006c000000146c,
  0x600060000000146c0006c0010000100000140000c0170a0150a0130a010ea010ca0000600045000060108a000060011100007000060006c000000046c0106c0006c000000146c0046c0106c0006c,
  0x150b0106a00007000060186c000200484c0130b0106a00007000060186c000200444c00a0a0080a000070000601c6c0186c0000001c6c0186c002100106a001110124a1242800006000510000600051,
  0x7000060188c002500086c0000000c6c0186c0086c0000000c6c0186c0086c0000001c6c0086c0000001c6c00c6c0186c0086c00610000200444c000060170b0106a00007000060186c000200504c,
  0x650000200444c000060170b0106a0000700006000200504c0174b0170b0150b0106a00007000060188c000200444c0170b0122a0080a000070000601c8c0188c000200284c0170b016ab010ab0106a,
  0x146c0006c000000146c0046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c008700000600000000400002000c8c0188c0088c0002001c8c0088c0002000c8c0188c0088c,
  0x100c000150174a0172a016ea016aa000060170b0108a000060008005c8c0408c0002c0100c000150174a0172a016ea016ca000060170b0108a0000600090000060108a00007000060006c000450006c,
  0x8005c8c0408c0002c0100c000150172a016ea016ca016aa000060170b0108a000060008005c8c0408c0002c0100c000150174a016ea016ca016aa000060170b0108a000060008005c8c0408c0002c,
  0x16cb00c6b000060088c000060008000c8c0088c000200204c0108a000060088c0000600490000200204c0108a00006000200204c0108a00006000200204c0108a00006000200204c0108a0000600290,
  0x88c0002c0100c000150174a0172a016ea016ca016aa000060170b0108a000060088c0008000c8c0088c0008000c8c0088c01704016ea010cb016aa0108a0146a0126a00e6a00a6a0e608000060088c,
  0x88c000800000600c8c0088c000800000600c8c0088c00140000060088c0102c000350100c00015016cb0146a0126a00e6a00a6a0e608000060088c00006000800000600c8c0088c006900014000006,
  0xa90000450150b0008c000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c0089000140000060088c0002c0100c000150174a0172a016ea016ca016aa000060170b0108a00006,
  0x6c000000046c0106c0006c000000146c0046c0106c0006c00a7000080000450008c000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00006,
  0x60008000c8c0088c00690000800408c0000c0166b0000600045000060408c001200408c00006000450408c00006000a00408c0000600090000060108a00007000060006c000000146c0046c0106c,
  0x148c0008c000000148c0048c0108c0008c000000048c0108c0008c00890000140174a0172a016ea016ca016aa000060170b000060088c0008000c8c0088c0008000c8c0088c00045010cb000060088c,
  0x46c0106c0006c000000146c0046c0106c0006c00a7000006001110000600060000450006c000000146c0006c00080000800008c0170b0166b00006000200504c0002c0150b000060008c00000,
  0x6c000000046c0106c0006c000000146c0046c0106c0006c00870000450006c000000146c0006c00045010ca010aa00007000060006c000000146c0046c0106c0006c000000146c0046c0106c0006c,
  0x10000060001000010001014000150000c0170a0150a0130a00006000450000600111010aa00007000060006c000450006c000000146c0006c000000146c0046c0106c0006c000000146c0046c0106c,
  0x6c000000146c0046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c008700144a0124a144281242800006001000010000100000450170a000060002c0000c000060010000100,
  0x100001000000600100000060002c0170a0150a0130a0000600045010aa0000600045000060108a00006000200444c000060170b0106a0011100007000060006c000000146c0006c000000046c0106c,
  0x600045010aa0000600045000060108a000060011100007000060006c000000046c0106c0006c000000146c0046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c00a7000100,
  0x46c0106c0006c000000146c0046c0106c0006c008700007200032000060023000033000060004000060000000146c0006c00100001000010000006000140000c0170a0150a0130a010ea010ca,
  0x6c0006000025000060008c000450002c000060130b0122a00007000060008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00a700006c000000046c0106c0006c,
  0x6000300001800230000200006000060000450000c0172b000060008c000600008c0170b00006000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00a700000700006,
  0x200484c0482c0130b0126b0000600c8c0088c0000000c8c0088c00410000060186c010aa00006000800186c0108a000060002001c6c0444c0011100007000060186c0000001c6c0186c0021000032,
  0xc0150a0130a010ea010ca000060170b000060088c0000000c8c0188c0088c0000001c8c00c8c0188c0088c0061000001000060186c0000c0150a0130a010ea010ca000060170b0166b000060088c,
  0x86c0000001c6c00c6c0186c0086c00610000200484c00007000060186c0010000100000250166b0164b0000600015000060186c0000c0170a0150a0130a010ea010ca000060000000001000060186c,
  0x482c0282c0000c010ea010ca0108a000060130b012ab010ab0126b00a6b0122a0000700006008cc0005200450000520001200006000130000600013000060001000c8c0088c0000000c8c0088c00410,
  0x8ec0164a000520002000cec018ec008ec0164a0005200650000200484c0482c000060130b012cb0126b00c6b0122a0000700006008cc0005200020048ec008d5028ac00895008750086c0284c0442c,
  0x130b0126b0122a0000700006008ec0002000cec018ec008ec0164a000520004000160000060482c0130b012cb010cb0126b0164a00c0a00007000060004512428000060004512428000060005000006,
  0x870018cc010840166b0000700006018cc0025000006001110001200006000100088c00000000400000200006008cc0005200040000140000c0150a010ea010ca010aa0108a0005200006008cc0088c,
  0x4ec010ec000ec00000014ec004ec010ec000ec00a70010840000700006000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec,
  0x170b0108a0166b000070000600060010840000700006000ec00025000ec000f4020cc05cac0088c0086c0202c000150174a0172a016ea016aa000060170b016cb0108a0166b0000700006000ec00000,
  0x10840000700006000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00870008cc0002000ccc018cc008cc0065000080018cc,
  0x60002000ccc018cc008cc00060010840000700006000ec00025000ec00020008cc0202c000060170b0108a0166b0000700006000ec00000004ec010ec000ec00000014ec004ec010ec000ec00a70,
  0x10ea010ca010aa0000700006000cc00025000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc008700086c00006001110086c000060011100006000400108400007,
  0xc0150a0130a000060170b010ea010ca010aa0166b0000700006000cc00000004cc010cc000cc00000014cc004cc010cc000cc00a70000140000c0150a0130a010ea010ca010aa0168a000060170b,
  0x17040150a0130a010ca010aa0142a0122a00007000060086c0000c0000600060000140000c0150a0130a010ea010ca010aa0168a000060170b010ea010ca010aa0000700006000cc00025000cc00014,
  0x282c0005200006016ab010ab0166b00a6b0000700006008cc00052004500005200012000060010000100017040150a0130a010ea010ca0142a0122a00007000060086c0000c00006001000010000100,
  0x2000d0c0190c0090c0000600001000060090c0124a12428000060002000d0c0190c0090c0124a1242800006006500086c0005200006016cb0166b00c6b0000700006008cc0005200020028ac0284c,
  0xcec018ec008ec000400016000006008ec0086c010cb0166b0122a0000700006000450000600045000060005000006008ec0124a12428000520002000cec018ec008ec0124a12428000520065000040,
  0x400000200006008cc000520004000100001000010000006000140000c0150a0130a010ea010ca010aa0000601084000060011100006008ec0170b0124a1242800052000070000600020,
  0x60007100a6a000060108400007000060108a0086a000060007100006000200444c0170b00007000060106a001110001200006000100088c0000000c8c0088c004100086c0000000c6c0186c0086c,
  0x25018ec0004501cec018ec0108400a8b0080a000070000601cec018ec00250000cc00025000cc00e6a0e6080000600000004cc010cc000cc0000600000014cc004cc010cc000cc0087000c6a0c608,
  0xa70000400108400a0a00007000060108400a0a001320000700006008ec00025008ec0108400a0a000d20000700006008ec010840000700006008ec0045000080018ec0170b0108a00a0a0000700006,
  0x18ec0004501cec018ec0108400a8b0080a000070000601cec018ec00250000cc00025000cc00e6a0e60800006000200202c000060170b0108a00a0a0000700006000cc00000014cc004cc010cc000cc,
  0x400108400a0a00007000060108400a0a001320000700006008ec00025008ec0108400a0a000d20000700006008ec010840000700006008ec0045000080018ec0170b0108a00a0a000070000600025,
  0x8700108400c8b0080a0000700006000010000600cec0108400c8b00e0a0080a000d2000070000600cec0047001ccc018cc010840000700006018cc0025000e6a00c6a0e6080c608000060006000060,
  0x14ec004ec010ec000ec008700108400a8b00007000060002500cec00470008cc0045000080018cc0170b0108a00007000060006000025000ec00000004ec010ec000ec00000014ec004ec010ec000ec,
  0x18cc002500088c00006001110088c000060011100006000600004001084000070000601084001320000700006008cc01084000d20000700006008cc0006000045000ec00000004ec010ec000ec00000,
  0x10ca008ec0000600025008ec010ca0000600650010aa008cc00450000140000c0150a0130a00006018cc0170b010ea010ca010aa0000700006010c4010aa00c6b00c0a0000700006018cc0000200006,
  0x168a000060170b010ea010ca010aa0000700006008940484c0100c000150172b0170b0130b010ea010ca010aa001320000700006008cc00045008cc000400002000cec018ec008ec0000600045010ea,
  0x10ea010ca0142a0122a00007000060088c0000c00006001000010000100017040150a0130a010ca010aa0142a0122a00007000060088c0000c0000600040000140000c0150a0130a010ea010ca010aa,
  0x2000d0c0590c0090c0124a1242800006004500088c0005200006016cb0000700006008cc0106b000520002000ccc018cc008cc0106b00052006500005200012000060010000100017040150a0130a,
  0x6008ec0004500006008ec0124a12428000520045000006001110000600051008cc000400002000d0c0590c0090c00006000800000605cac0174a016aa0168a00e6b000060090c0124a1242800006,
  0x6004500005000006001000010000100017040150a0130a010ea010ca0142a0122a00e0a00c0a0000700006008cc0088c0000c0000600040010840124a12428000520000700006010840126b00007,
  0x600a6a00006000140000c0150a0130a010ea010ca010aa000060168b0108b0086a0000600071000060170b0124a00a0a124280000700006000020000600d0c0090c00006000450090c0124a12428,
  0x170b016ab010ab00a6b0122a000070000600d0c0090c0124a124280005200006000400006000060008740100c000150126a00e6a00c6a0e6080c60800006000140000c0150a0130a010ea010ca0108a,
  0x18cc008cc0106b0005200040000400004000020028ac0086c0284c0282c010ab00a6b0000600d0c0090c0088c0124a12428000520000700006000140000c0150a0130a010ea010ca0108a00006058ec,
  0x200484c0482c000060172b0170b0130b0126b0122a0000700006018ac00145018ac000200284c0172b0130b016ab012ab0126b0122a0000700006018ac0025000c8c0088c00000000400002000ccc,
  0x126b0122a000070000600112000120000600010008ac00045008ac0002000cac018ac008ac00650000200504c0174b0172b0152b0130b0126b0122a0000700006018ac000200484c0172b0000700006,
  0x60000000000000400002000cac018ac008ac0002000cac018ac008ac000000001300006000200484c0482c00052000060172b0130b0126b0122a00052000120000700006001000172b0170b0130b,
  0x484c0130b000070000600136000200484c000060130b0122a0000700006000720c609000d60006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c008700007200032,
  0xccc008cc00410000720188c00c6b000060484c00007000060188c010840166a0146a00a6a0086a00072000060308c00c6b000060484c000060130b00007000060188c0000001c8c0188c00210000c0,
  0x188c000000007300006008cc0000000ccc018cc008cc0007300006008cc0000001ccc00ccc018cc008cc00610016640007200006008cc01464000720000600ccc008cc010640007200006008cc00000,
  0x166a0146a00c6a00a6a0007200006004700088c0000001c8c00c8c0188c0088c00610012840108b0166a0106a00a6a0086a00072000060308c0504c0484c00c6b000060504c0152b0130b0000700006,
  0x86a000720000600060020cc0484c0204c000060128b00c0a00a0a0080a000070000600cac01c2c0166a0146a00c6a0086a0007200006000c00484c0000600c0a00a0a0080a000070000600cac01c2c,
  0x600ccc008cc000c00484c0130b00c0a000070000600ccc008cc0000000ccc008cc004100000600c6a0007200060020cc0484c0204c000060128b00a0a0080a000070000601c2c0166a0146a00a6a,
  0x601cec0284c0172b0170b0130b016ab012ab010ab0166b00c0a000720000700006018ec00250008cc00000000010000601c2c0166a00072000520001200006000130000700006000130000600010,
  0x170b0130b0166b00c0a0000700006018ec00073000060172b0170b0130b0166b00c0a000070000600025018ec0010000006008cc030ac0172b0170b0130b0166b0080a000070000601cec018ec000c0,
  0xc0a0000700006008ec00025008ec000c0008ec0000600025008ec00450000c00000601cec0504c0174b0172b0152b0170b0150b0130b0166b00c0a000720000700006018ec000c0000060484c0172b,
  0x720000600060020cc0484c0204c000060128b00c0a00a0a0080a000070000600cac01c2c0166a00c6a00a6a0086a0007200006000000004000025008ec000c0000060484c0172b0170b0130b0166b,
  0x130b016ab012ab0000700006018ac002500088c0000000c8c0188c0088c0000000c8c0188c0088c0006000060020cc0484c0204c000060128b00c0a00a0a0080a00007000060146a00c6a00a6a0086a,
  0x60504c0174b0172b0152b0130b0000700006018ac00073000060484c0172b0000700006018ac00073000060172b0170b0130b0000700006018ac00045018ac00045018ac00073000060284c0172b,
  0x2000cac018ac008ac0002000cac018ac008ac000250146a00c6a00a6a0086a00006008ac00045008ac00001000060146a0106a00a6a0086a0007200006008ac0002000cac018ac008ac0065000001,
  0xcac018ac008ac0000001cac00cac018ac008ac0061000000008ac0170b0000601264000720000600cac008ac0000000cac008ac0041000007000060188c0000001c8c0188c002100006c0000000040,
  0x188c000000016000006001600000600160000060000100006008ac0006c05c4c0174a0172a016ea016ca016aa00006000200208c0242c0202c000060168a00006001710170b00006008ac0000600000,
  0xcac008ac0000000cac008ac004100088c0000001c8c00c8c0188c0088c0061000001000060170b0130b0128b0108b0146a0106a00a6a0086a00072000060308c0188c00c6b000060484c0000700006,
  0x6008ac00000000400007200052000120000600013000060001000013000130126400c0a00072000070000600073000060130b0126b0122a00c0a0007200007000060004500045000130000600050,
  0xa640007200006008ec004500012000006018ec000140000c0150a0130a010aa0108a00006018ec000c00000601cec018ec000a0018ec00006002500000600c6a0c6080007200072000060170b00007,
  0x60106a0007200070008ac0000000cac008ac004100088c0000000c8c0188c0088c0000000040012640007200006008ec000140000c0150a0130a010aa0108a00006010eb008ec000c0008ec00006,
  0x16eb010ca010aa0108a00006018ec00c640007200006018ec00006000a0018ec0000600250008ac000060000700006000a0040cc0170b00a0a00007000060106a0007200080040cc0170b0080a00007,
  0x126a0007200001000060006c05c4c0174a0172a016ca016aa0168a00006008ec000c0008ec00c6a0007200006000a0008ec00a6a00072004500012000006018ec0016000006008ac0000c0150a0130a,
  0x80a00007000060126a000720007000cac008ac00060008940088c000750006c05c4c0174a016ea016ca016aa0168a00006040cc0124b00006040cc0170b00007000060106a000720004000120008ec,
  0x126a00072001600482c00c0a00007000060010000006048cc0484c0172b00c0a00007000060126a00072000a0048cc0484c0172b00c0a00a0a00007000060126a0007200080048cc0484c0172b00c0a,
  0x2000020000600000000000000600000100006048cc0484c0172b00c0a0000700006
]
private def s9 : State := State.mk 4 19347538939926218956558586 11157179742330583634649508816482662725234437 8095756675513551 2818864 86289846 58902404534 4503599627371520 0 158456325028528675187088949248 0 16777224 0 [(1, 8, 4)]
private def w9 : List Nat := [
  0x42c0102c0002c000000042c0102c0002c008700164a0144a0124a12428000060001800006000510122a0000600040000180005100e2a0e208000060003100c2a0c208000060003100a2a0a20800006,
  0x108400006001110086a000060007100007000060002c000000142c0042c0102c0002c000000042c0102c0002c000000142c0042c0102c0002c00a70000000142c0002c000000142c0002c000000142c,
  0x900000600c8c0000600470000320000600030000650000601c4c00230000000144c0004c000000144c0044c0104c0004c00a3000e6a0e6080000600a640000600071010ca0000600111010aa00006,
  0x1500006018ac0008001cac018ac000c0018ac00006000a0018ac0008001cac018ac0029000045000060101400015000060004500006000010000600080044ac0000600080044ac000060004500006,
  0x2001cac00cac018ac008ac0069000001008ac0101400015000060008000cac008ac0004500006008ac000e0008ac0008000cac008ac0008000cac008ac0049000001018ac00120018ac0000601014,
  0x4ac000ac00080004ac000ac00080004ac000ac008900000100006008ac0101400015000060002000cac018ac008ac00080008ac0002001cac008ac0002000cac018ac008ac0002000cac018ac008ac,
  0x1014000150146a0126a146480007200006000140166a0126a166480007200006000140166a0146a166481464800072000060008000000014ac000ac00000014ac000ac00000014ac000ac00000014ac,
  0x16648146480e60800006001000010000100000060010000100000450170a0150a0130a010ea000060006001014000150166a0146a0126a16648146480000600020000200003300006000330000600060,
  0x510124a1242800006000510000600051000060001800006000510142a00006000310122a00006000400004000060000000142c0002c000000142c0002c0006000060000140166a0146a0126a00e6a,
  0x6c000000146c0006c000000146c0046c0106c0006c000000046c0106c0006c008700003200006000300002c000000142c0042c0102c0002c000000142c0042c0102c0002c00a300144a1442800006,
  0x60006c000000146c0046c0106c0006c000000046c0106c0006c00a70001000010000100000060002c0170a0150a0130a00006000450108a00006000200444c000060170b0106a001110000700006,
  0x106c0006c000000046c0106c0006c0087000072000320000600230000330000600060000000146c0006c0010000100000140000c0170a0150a0130a010ea010ca00006000450108a000060011100007,
  0x60003000230000200006000060000000148c0008c000600008c0170b00006000000148c0048c0108c0008c000000048c0108c0008c00a7000007000060006c000000146c0006c000000146c0046c,
  0x7000060088c000000088c004100106a00111000060017100006001710006c000000146c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c000000046c0106c0006c0087000032,
  0x750444c0170b016aa0168a00a0a0080a000070000601c8c0188c0000001c8c0188c0021001074000750170b016aa0168a0106a0017200007000060002500c8c0088c000200444c0170b016aa0168a,
  0x600006000450000600000000000000000cac018ac008ac0000001cac008ac0000001cac00cac018ac008ac006100188c000200484c0172b0170b0130b016aa0168a0106a00007000060188c01074,
  0x108a000060011100007000060006c000000146c0046c0106c0006c000000046c0106c0006c00a7000160000060016000160000060016000006001600004500006000060010000100001000000600045,
  0x18cc00006000a0018cc0000600080018cc0000600250018ac00120018ac000060000001cac018ac0021000045008ac0000000cac018ac008ac0000001cac00cac018ac008ac00610000000088c00410,
  0x200484c0482c0130b0126b0000600c8c0088c0000000040000c0008cc018b50170b0166b0000600020028ac018ac0284c0282c010ab00a6b0000600ccc008cc0008000ccc008cc004500004500006,
  0xccc018cc008cc006500004500006018cc00006000a0018cc0000600080018cc0000600250018ac00120018ac000060000001cac018ac002100000001c8c00c8c0188c0088c00610000450166b0088c,
  0x10000100001000000600045000060000c0170a0150a0130a010ea010ca0000600000000450088c0000000c8c0188c0088c0000000040000c0008cc018b50170b000060002000ccc018cc008cc00020,
  0x106c0006c0087000072000320000600060000000146c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c000000046c0106c0006c0087000072000320000600060000000146c0006c,
  0x60188c000200244c0204c000060168a0108b0080a00007000060188c0000001c8c0188c002100086a000060007100006001710006c000000146c0006c000000146c0046c0106c0006c000000046c,
  0x80a0000700006008ac0000000cac018ac008ac0000001cac00cac018ac008ac006100088c000000088c00410000200244c0204c000060080a00007000060188c000800484c0168a0128b0080a00007,
  0x188c0000001c8c0188c002100146a0126a0106a000060002501c2c00c6a0c608000060007100a6a0000600000000000088c0080a00007000060002500c8c0088c0000000073000060088c0108b0106b,
  0x8ac0000001cac00cac018ac008ac00610001200000600cac008ac00000008ac00000008ac00410000060106a0142a0122a00a0a0080a00007000060188c000010000601c8c0188c000010000601c8c,
  0x8ac0000001cac00cac018ac008ac0000001cac00cac018ac008ac006100088c000060142a0122a00a0a00007000060088c000000088c00410000000000001cac00cac018ac008ac0000001cac,
  0x160001600000600045000060000600060000600000101c2c0146a0126a0106a00c6a0c608000060006000000000000088c0170b0106a0142a0122a00a0a0000700006000010000600c8c0088c00000,
  0x484c0482c0130b0126b0000600c8c0088c000000088c00410000060186c0108a000060002001c6c0444c0011100007000060186c0000001c6c0186c0021000032000060003000020000600016000006,
  0x140174a0172a016ea016ca016aa000060170b000060088c0000000c8c0188c0088c0000001c8c00c8c0188c0088c00610000140174a0172a016ea016ca016aa000060170b0166b000060088c00020,
  0xc8c0088c000000088c004100086c0000001c6c00c6c0186c0086c00610000200484c00007000060186c0010000100000010000600015000060186c0000c0170a0150a0130a010ea010ca0000600000,
  0x600000028ac0284c0170b016ab010ab0108a0166b0142a0122a0000700006018cc0000200006018cc0025000006001110001200006000100088c0000000013000060001300006000130000600010,
  0x108a00006008cc0170b0108a0142a0122a00007000060002000ccc018cc008cc0002000ccc018cc008cc00650000140174a0172a016ea016ca016aa00006018cc0170b0108a0166b0142a0122a00007,
  0x86c0000000c6c0186c0086c000000000000013000060010000100017040150a0130a010ea010ca0142a0122a00007000060086c00006000400000100006008cc0088c0174a0172a016ea016ca016aa,
  0x45000060170b0168a0106b0142a0122a00007000060002500ccc008cc016840108b0106b0086b0142a0122a000070000600ccc008cc004500001200006000100088c000000088c004100000600171,
  0x6006500168a000060170b0168a0142a0122a000070000600000028ac0284c0170b016ab010ab0168a0106b0142a0122a0000700006018cc016840108b0106b0142a0122a0000700006018cc00250,
  0x146c0046c0106c0006c000000046c0106c0006c008700007200032000060000000160000060016000045000060086c00006000000004500c8c0088c0000000013000060004000040000530000600053,
  0x601264000720000600cac008ac00000008ac004100080a00007000060188c0000001c8c0188c00210000450080a0000700006000720c609000d60086a00006000710006c000000146c0006c00000,
  0xc8c0188c0088c0061000001000060308c0188c00c6b000060484c0080a00007000060188c000000107400075000060000000cac018ac008ac0000001cac00cac018ac008ac0061001074000750170b,
  0x122a000070000601ccc018cc00250008ac00000008ac004100088c0000000c8c0188c0088c0000001074000750170b0080a0000700006008ac0004500cac008ac00000008ac004100088c0000001c8c,
  0x70000600ccc008cc00450000010000601ccc018d50170b0080a00072000070000600001000060284c0170b016ab010ab0106b0080a0000700006018cc000c00204c0170b0168b0108b0106b0142a,
  0x1c8c0188c002100146a0126a0106a00c6a0c6080000600000000000004500cac008ac0004001074000750170b0106b0080a00007000060002500ccc008cc00001000060204c0170b0168b0108b0106b,
  0x107400075000060000001cac00cac018ac008ac0000001cac00cac018ac008ac006100142a0122a00c0a00007000060088c000000088c00410000010000601c8c0188c000010000601c8c0188c00000,
  0x42c0102c0002c000000142c0042c0102c0002c00a300164a0000600020000200006000060000600000001074000750170b0106a0142a0122a00c0a00007000060088c000010000600c8c0088c00000,
  0x204c0202c0108b0086b0000600c8c0088c0000000c8c0088c0045000007000060186c000200204c00007000060186c0000001c6c0186c0025000032000060003000230000000142c0002c000000142c,
  0x186c0086c00650000200504c00007000060186c000400002000c8c0188c0088c0002000c8c0188c0088c0000001c8c00c8c0188c0088c00650000200504c0502c0150b0146b0000600c8c0088c00020,
  0x14ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac0087000c8c0088c0000000c8c0088c004500086c0002000c6c0186c0086c0000001c6c00c6c,
  0x204c0202c000060108b0086b00c0a0000700006000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00a7000000014ac000ac00045000ac00000014ac000ac00000,
  0x6000200484c0152b0150b0130b0146b0142a00c0a0000700006018ac000200504c0502c000060150b0146b0142a00c0a00007000060021000c8c0088c0006000045000ac00000014ac000ac00020,
  0x46c0106c0006c00870000720003200006000400002000c6c0186c0086c000400000000045008ac0000000cac018ac008ac0000000cac018ac008ac0061000045018ac000200504c0150b00c0a00007,
  0x60388c0504c0204c00e6b000060204c0150b0148b0142a00007000060188c0000001c8c0188c002500006c000000146c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c00000,
  0x10aa0108a0126a00c6a00a6a0086a0c60800072000060388c00e6b000060504c000060150b0142a00007000060188c000a001c2c0174a0152a014ca014aa0108b0126a0106a00c6a00a6a0c60800072,
  0x7200006008cc00000008cc0041000025018cc0012000006038cc018cc000060000001ccc038cc018cc0504c0150b000720000600210000720188c00e6b000060504c00007000060188c01304010ca,
  0xe60800072000060150b0142a000720000700006002100088c0002000c8c0188c0088c0000001c8c00c8c0188c0088c006500000000025008cc000450000600ccc01264000720000600ccc008cc01064,
  0x45018ac0007300006018ac010eb00e6b00072000060504c0150b0000700006018ac010e4010ca010aa0108a00e6b00072000060484c0152b0150b0130b0142a0000700006018ac000e00504c00e6a,
  0x504c0150b00e0a00c0a000070000600cac008ac0004500cac008ac01014000150126a00c6a00a6a0086a0c6080007200006010eb00e6b000060504c000060142a00007000060007200000008ac00410,
  0x146c0006c000000146c0046c0106c0006c000000046c0106c0006c0087000072000320000600060000400002000c8c0188c0088c0000000045008ac000140174a0170b010eb00e6b0007200006008b5,
  0xa001c2c0152a014ea014ca014aa0108b0126a0106a00c6a00a6a0c60800072000060588c0504c0204c0166b000060204c0150b0148b0142a00007000060188c0000001c8c0188c002500006c00000,
  0x65000045000720188c0166b000060504c00007000060188c01304010ea010ca010aa0108a0126a00c6a00a6a0086a0c60800072000060588c0166b000060504c000060150b0142a00007000060188c,
  0x60484c0152b0150b0130b0142a0000700006018ac00160000060504c0166a1664800072000060150b0142a000720000700006002100088c0002000c8c0188c0088c0000001c8c00c8c0188c0088c,
  0x166b000060504c000060142a00007000060007200000008ac0041000045018ac0007300006018ac0170b0166b00072000060504c0150b0000700006018ac01704010ea010ca010aa0108a0166b00072,
  0x160008ac0166a166480007201014000150170b0166b00072000060504c0150b00c0a000070000600cac008ac0004500cac008ac01014000150126a00c6a00a6a0086a0c60800072000060170b,
  0x600c8c0088c0000000c8c0088c0045000007000060186c000200204c00007000060186c0000001c6c0186c002500003200006000300002000060000000146c0006c000400002000c8c0188c0088c,
  0x504c00007000060186c000400002000c8c0188c0088c0002000c8c0188c0088c0000001c8c00c8c0188c0088c00650000200504c0502c0150b0146b0000600c8c0088c000200204c0202c0108b0086b,
  0x150b0146b0000600cac008ac000200204c0202c0108b0086b0000600cac008ac0000000cac008ac004500000700006002100086c0002000c6c0186c0086c0000001c6c00c6c0186c0086c0065000020,
  0xcac008ac0000000cac008ac004500088c0000000c8c0188c0088c0000000c8c0188c0088c00610000200504c0150b00007000060188c000200484c0130b00007000060188c00040000200504c0502c,
  0x40000140130a010ea010ca010aa0108a000060174b0170b0150b0146b0142a000070000600cac008ac000140000c0150a0130a010ea010ca010aa000060170b0168b0108b0086b0000700006,
  0x150b0148b0142a00007000060188c0000001c8c0188c002500006c000000146c0006c000000146c0046c0106c0006c000000046c0106c0006c00870000720003200006000400002000c6c0186c0086c,
  0x72000060308c00c6b000060504c000060150b0142a00007000060188c000a001c2c0174a0152a014ea014aa0108b0166a0126a0106a00a6a1664800072000060308c0504c0204c00c6b000060204c,
  0x4100012000006030cc018cc000060000001ccc030cc018cc0504c0150b000720000600210000720188c00c6b000060504c00007000060188c01304010ea010aa0108a0166a0126a00a6a0086a16648,
  0x6002100088c0002000c8c0188c0088c0000001c8c00c8c0188c0088c0065000000016640007200006008cc000060004500ccc01264000720000600ccc008cc010640007200006008cc00000008cc,
  0xc6b00072000060504c0150b0000700006018ac010c4010aa0108a00c6b00072000060484c0152b0150b0130b0142a0000700006018ac000c00504c00c6a0c60800072000060150b0142a0007200007,
  0x70000600cac008ac0004500cac008ac01014000150166a0126a00a6a0086a166480007200006010cb00c6b000060504c000060142a00007000060007200000008ac004100007300006018ac010cb,
  0x2c008700164a0144a0124a14428124280000600040000200002000060000000146c0006c000400002000c8c0188c0088c0000000045008ac0000100006010cb00c6b00072000060504c0150b00c0a,
  0x142c0042c0102c0002c000000042c0102c0002c000000142c0042c0102c0002c00a70000000142c0002c000000142c0002c000000042c0102c0002c000000142c0042c0102c0002c000000042c0102c,
  0x101400015000060184c0000001c4c0184c00210010ea0000600111010ca00006010a4000060011100a6a000060086400006000710108a000060011100007000060002c000000042c0102c0002c00000,
  0x10ea0000600100000450170a0150a0130a0000600000000450166b0084c01014000150130b0126b0000600c4c0084c0101400015000060084c0000000c4c0084c00410000450184c001200184c00006,
  0x1014000150166a0146a0126a00e6a166480e608000060006000034000150166a0146a0126a1664800006010140001500e6a0e608000060007100c6a0c608000060010000100000450170a0150a0130a,
  0x40000400004000060000000142c0002c000000142c0002c0010000100001000000600045000060170a0150a0130a010ea010ca000060006000060
]
private def s10 : State := State.mk 4 19347536633520259789246714 11151733894906779683522195341810379029258245 13958351 2818864 3510 58902408630 0 0 0 0 0 0 []
private def w10 : List Nat := [
  0x142c0042c0102c0002c00a300162a0142a0122a0000600018000310082a0820800006000310000c000000040c0100c0000c000000140c0040c0100c0000c0083000e0a00c0a00a0a0080a00006,
  0x1c8c00c8c0188c0088c00610000200484c0482c0130b0126b0000600c8c0088c0000000c8c0088c0041000007000060186c0000001c6c0186c0021000032000060003000230000000042c0102c0002c,
  0xa0a0000700006018cc0025000012000060001000c8c0088c0000000c8c0088c004100086c0000001c6c00c6c0186c0086c00610000200484c00007000060186c000000000000c8c0188c0088c00000,
  0xc6b00c0a00a0a0000700006000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00870018cc00000020ac0204c0130b0128b0108b0126b0122a,
  0x16ca014ca00caa00c8a000060130b012cb010cb0126b00c6b0122a00c0a00a0a0000700006000ec00000004ec010ec000ec00000004ec010ec000ec00a7000025000ec000200484c0130b012cb010cb,
  0x484c0130b00a0a0000700006000200484c0482c000060130b0126b0122a00a0a00007000060006000025000ec000200484c0130b012cb010cb00c6b00c0a00a0a0000700006000ec000140000c010ea,
  0xec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00870008cc00000028ac0130b012ab010ab0126b0122a0000700006008cc000060002000ccc018cc008cc0065000020,
  0x10cb0126b0122a00c0a00a0a0000700006000ec00000004ec010ec000ec00000004ec010ec000ec00a7000025000ec000200484c0130b012cb010cb00c0a00a0a0000700006000ec00000004ec010ec,
  0x400002000ccc018cc008cc0002000ccc018cc008cc0006000025000ec000200484c0130b012cb010cb00c0a00a0a0000700006000ec000140000c010ea016ca014ca00caa00c8a000060130b012cb,
  0xa0a0000700006008cc00052008740086c0204c0442c0482c0202c000150000c0150a010ea010ca000060130b0128b0108b0126b0086b0122a00a0a0000700006008cc0005200450000520001200006,
  0x2000cec018ec008ec0144a144280005200650000200484c0482c000060130b012cb0126b00c6b0122a00a0a0000700006008cc0005200020028ac0484c0482c000060130b012ab0126b00a6b0122a,
  0x12428000060004512428000060005000006008ec0144a144280005201504010ea010ca0108a0146b0005200006028ac0130b012ab010ab0126b0142a0122a0000700006008ec0144a144280005200006,
  0x6008cc00052000400002000cec018ec008ec0002000cec018ec008ec0144a14428000520004000140000060482c0130b012cb010cb0126b0142a00c0a00a0a000070000600045124280000600045,
  0x60188c0000001c8c0188c002100006c000000046c0106c0006c000000046c0106c0006c000000046c0106c0006c00870000720003200006000000000000c6c0186c0086c00000000000004000002,
  0xc6b000060484c00007000060188c000800188c0007501c2c000150000c0170a0150a010ea010aa0108a0166a0146a00a6a0086a0a60800072000060308c00c6b000060484c000060130b0122a00007,
  0x7000060188c000000000000ccc018cc008cc0007300006008cc0000001ccc00ccc018cc008cc0061001464000720000600ccc008cc010640007200006008cc0000000ccc008cc00410000720188c,
  0x4100088c0000001c8c00c8c0188c0088c00610000800006c01c2c0172a0150b012ea012aa0128a0166a0106a00a6a0086a0a60800072000060308c0504c0484c00c6b000060504c0152b0130b0122a,
  0x130b0148b0128b0108b0146b0142a0122a00c0a00a0a0000700006018cc0025000cac008ac0007300006010cb00c6b00072000060484c0130b00c0a00a0a000070000600cac008ac0000000cac008ac,
  0x152b0150b0130b0146b0142a0122a00c0a00a0a00072000070000600025018cc000600088c0152b0150b0130b0146b00c6b0142a0122a00a0a0000700006018cc0000600100000060204c0152b0150b,
  0x18cc010c4010aa0108a00c6b00072000060504c0152b0150b0130b0122a00c0a00a0a00072000070000600073000060484c0152b0150b0130b0146b0142a00c0a00a0a0000700006018cc0007300006,
  0x7200007000060007200025008cc000c0008cc00c6a0c6080007200025008cc00045008cc0045000100000060584c0174b0172b0152b0170b0150b0130b0146b0142a0122a00c0a00a0a0000700006,
  0x60000000000000c8c0188c0088c0000000c8c0188c0088c000000004000025008cc00073000060484c0152b0150b0130b0146b0142a00c0a00a0a0000700006008cc014640142a0122a00c0a00a0a,
  0x20000200002000020
]
set_option maxHeartbeats 0 in
private lemma start0 : (orbits4Lo.drop 14).map (fun o => mkBase 4 o.1 o.2) = [s10] := by decide +kernel

set_option maxHeartbeats 0 in
private lemma out0 : ∃ certs : List PackedStream, checkOrbits 4 (orbits4Lo.drop 14) certs = true := by
  have h0 : chkP s0 2558 w0 [] = true := by decide +kernel
  have r0 : CanRefute s0 := chkP_sound h0 (List.forall_mem_nil _)
  have h1 : chkP s1 4149 w1 [] = true := by decide +kernel
  have r1 : CanRefute s1 := chkP_sound h1 (List.forall_mem_nil _)
  have h2 : chkP s2 2592 w2 [] = true := by decide +kernel
  have r2 : CanRefute s2 := chkP_sound h2 (List.forall_mem_nil _)
  have h3 : chkP s3 2577 w3 [] = true := by decide +kernel
  have r3 : CanRefute s3 := chkP_sound h3 (List.forall_mem_nil _)
  have h4 : chkP s4 3166 w4 [] = true := by decide +kernel
  have r4 : CanRefute s4 := chkP_sound h4 (List.forall_mem_nil _)
  have h5 : chkP s5 3582 w5 [s1, s2, s3, s4] = true := by decide +kernel
  have r5 : CanRefute s5 := chkP_sound h5 (List.forall_mem_cons.mpr ⟨r1, List.forall_mem_cons.mpr ⟨r2, List.forall_mem_cons.mpr ⟨r3, List.forall_mem_cons.mpr ⟨r4, List.forall_mem_nil _⟩⟩⟩⟩)
  have h6 : chkP s6 3807 w6 [] = true := by decide +kernel
  have r6 : CanRefute s6 := chkP_sound h6 (List.forall_mem_nil _)
  have h7 : chkP s7 4599 w7 [s6] = true := by decide +kernel
  have r7 : CanRefute s7 := chkP_sound h7 (List.forall_mem_cons.mpr ⟨r6, List.forall_mem_nil _⟩)
  have h8 : chkP s8 3758 w8 [s7] = true := by decide +kernel
  have r8 : CanRefute s8 := chkP_sound h8 (List.forall_mem_cons.mpr ⟨r7, List.forall_mem_nil _⟩)
  have h9 : chkP s9 2520 w9 [s0, s5, s8] = true := by decide +kernel
  have r9 : CanRefute s9 := chkP_sound h9 (List.forall_mem_cons.mpr ⟨r0, List.forall_mem_cons.mpr ⟨r5, List.forall_mem_cons.mpr ⟨r8, List.forall_mem_nil _⟩⟩⟩)
  have h10 : chkP s10 708 w10 [s9] = true := by decide +kernel
  have r10 : CanRefute s10 := chkP_sound h10 (List.forall_mem_cons.mpr ⟨r9, List.forall_mem_nil _⟩)
  apply exists_orbits 4
  rw [start0]
  exact List.forall_mem_cons.mpr ⟨r10, List.forall_mem_nil _⟩

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 :=
  out0
