import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1

open private State State.mk State.m State.rYes State.rNo State.uYes State.uNo State.rdLo State.rdHi
  State.aMask State.aNo State.aNbr State.aForb State.acCnt State.cap8 State.aEdges
  PackedStream checkStream unpackChunk unpackStream runStep runBranchAW runBranchE
  getAEdge addAEdge setRdLo setRdHi setRNoSameW setANoSameC or12
  runMatchRemAC runMatchRemAW runMatchRemA runBranchTY runBranchTX runBranchTC
  checkStates
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1
open private subLeaves9 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
open E19K6Cert E19K6Split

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

private lemma exists_states : ∀ l : List State, (∀ s ∈ l, CanRefute s) →
    ∃ certs : List PackedStream, checkStates l certs = true
  | [], _ => ⟨[], rfl⟩
  | s :: l, h => by
    obtain ⟨ps, hp⟩ := exists_stream (h s (by simp))
    obtain ⟨cs, hc⟩ := exists_states l fun t ht => h t (by simp [ht])
    refine ⟨ps :: cs, ?_⟩
    unfold checkStates at hc ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    simp [hp, hc.1, hc.2]

private def s0 : State := State.mk 4 2700480864046866565986563370775966254584058 11233403075637713037254764539998420871458565 3249234737760267351027 12635148 42971286966 58902371766 2363489084444036304931 292733975779082268 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5)]
private def w0 : List Nat := [
  0x85500006016ea0168a0188c0088c0002000c8c0188c0088c008500000600111001110006c000000046c0106c0006c000000146c0046c0106c0006c004300000600071000060005100c2a0c20800006,
  0x700006010a40168a00c0a00007000060000200006000900188c0088c0002000c8c0188c0088c00a500185400855016ea000060088c0168a00001000060088c0084c016ea000060188c0088c01854,
  0x106a0000700006010a40168a00e0a0000700006010a40168a00c0a0000700006000020000600290010a40168a0000700006010a40168a0000700006010a40168a0106a0000700006010a40168a00e0a,
  0x2000cac018ac008ac00890000010124a00006000ac000010144a00006000ac00000004ac010ac00000004ac010ac000ac00000014ac004ac010ac000ac00490010a40168a0000700006010a40168a,
  0x18ac008ac0000100006018ac008ac0002001cac008ac0002000cac018ac008ac0002000cac018ac00a90000010122a00006018ac008ac018540085500006016ea0168a008ac0002000cac018ac008ac,
  0x8c000000048c0108c0008c000000148c0048c0108c0008c00470000060006c000060004000001000060088c016ea000060188c0088c001200188c0088c0002001c8c0088c00080000010122a00006,
  0x8c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c006700009400855000060168a0008c000250008c000250008c000000048c0108c,
  0x168a0188c0088c0002000c8c0188c0088c008500006c001000010000006001000000600045000060006c00006001000010000006000600009400855000060168a0008c0168400007000060008c00025,
  0x14ac004ac010ac000ac004700188c0088c0002000c8c0188c0088c00a5000001000060006c0000600855016ea000060088c0168a000250188c0088c00001000060006c000060085500006016ea,
  0x14ac004ac010ac000ac00000014ac004ac010ac000ac0067000025000060006c00006000060168a000ac0000100006000ac000010144a00006000ac00000004ac010ac000ac00000004ac010ac000ac,
  0x88c0006000025000060006c00006000060168a000ac0000100006000ac000010000600006000ac0006c016ea00006000010144a00006000ac00000004ac010ac000ac00000004ac010ac000ac00000,
  0x7000060088c000250085500006016ea0168a0188c0088c0002000c8c0188c0088c008500006c00040000250188c0088c00025000060088c0006c016ea000060088c00001000060088c000060188c,
  0x18ac008ac0000600100018ac008ac0000600025018ac008ac000060002000cac018ac008ac0000600a5000025000060002500006000250000600025000060025000855016ea000060088c0168a01684,
  0x520000600025000060168a0124a000520000600001000060170a0168a0124a0104a0005200006002500188c0088c0002000c8c0188c0088c00a5000040016840104b0000700006008ac0000600120,
  0x670016840000700006000cc0000100006000cc0000100006000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00470000060002500855000060170a0168a0104a,
  0x60016840000700006000cc0168400007000060000100006000cc0000100006000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc,
  0x148c0048c0108c0008c004700e6090085510429000060011100116000060168a0006c000400168400007000060088c0000100006016ea000060188c0088c0002500006000060188c0088c00040,
  0x148c0048c0108c0008c000000148c0048c0108c0008c0067000001000060008c001200108c000950008c000060000100006000060008c00006000000048c0108c0008c000000048c0108c0008c,
  0x60185500006017040104a1064900060016840011200007000060008c00001000060008c001200108c000950008c0000601684001120000700006000000048c0108c0008c000000048c0108c0008c,
  0x46c0106c0006c000000146c0046c0106c0006c004700126a0000600071000060007100e6a0e60800006000710000600020000740085500100001000000600100000060010000006000450e6090e209,
  0x8500014000006016ea016ca016aa0168a00007000060188c0088c0002001c8c0188c0088c0002001c8c0188c0088c0002001c8c0188c0088c0002001c8c00c8c0188c0088c00a500006c000000146c,
  0x6016ea0000600031000060025000006018540085500006016ca00006000510014000006016ea016ca016aa0168a00007000060188c0088c0002001c8c0188c0088c0002001c8c00c8c0188c0088c,
  0x6016840000700006001760006c0004000040000010124a0104a12648106480000600040000010104a106480005200006000010124a12648000520000600065000450000600045000060185400855,
  0x510008c000000148c0048c0108c0008c000000148c0048c0108c0008c004700002001c6c0186c0086c0002001c6c0186c0086c0002001c6c00c6c0186c0086c008500146a00006000600185400855,
  0x60002001cac00cac018ac008ac0000600a500006500006000010144a146480005200006000650000600250000060006500006016840128a00007000060003100006018540085500006016ca00006,
  0x700006001760008c00040000010144a0104a1464810648000060006500006000400002001cac008ac0104a1064800052000060002000cac018ac008ac000060002001cac008ac0144a1464800052,
  0x8c000000048c0108c0008c000000148c0048c0108c0008c004300186c0086c0002001c6c0186c0086c0002001c6c0186c0086c0002001c6c00c6c0186c0086c00a500006001854008550000601684,
  0xcc004d000025016840128a00c0a0000700006000250002500025000d000000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000025000ac00000014ac004ac010ac000ac0047000025,
  0x1ccc018cc008cc0002000ccc018cc008cc008d000001000cc00025000cc0000100006004cc000cc00000014cc004cc000cc006d000001000cc00025000cc0000100006004cc000cc00000014cc004cc,
  0x18cc008cc000ac0008c000060002001ccc018cc008cc000ac0008c000060002000ccc018cc008cc000ac0008c0000600ad0000c0000c0000c0000c0000c000006002d00002001ccc018cc008cc00020,
  0x2001c6c00c6c0186c0086c008500146a0126a00006000400002001c6c0186c0086c00020000250008c000010008c0006000025000ac000c00002001ccc018cc008cc000ac0008c000060002001ccc,
  0x950170a00000004ac010ac000ac00000014ac004ac010ac000ac006300008c000000148c0048c0108c0008c000000148c0048c0108c0008c004700002001c6c0186c0086c0002001c6c0186c0086c,
  0x60011100006001110000600854000060085500006016ca000060005100025000ac00025000ac00000004ac010ac000ac0043000854000060170a000ac00025000ac00025000ac00140000ac0108c,
  0x40000010144a0124a146481264800006001000010000006001000000600001000060008c0000600855000060168a0000600100001000000600854000060008c016ca000060087400855000060168a,
  0x4ac010ac000ac00000014ac004ac010ac000ac0063000001000ac00001000ac0000100006000ac00006000ac00000004ac010ac000ac004300085500006016840000700006001760008c00020,
  0x186c0086c0002001c6c0186c0086c0002001c6c00c6c0186c0086c00a50000600002001704016ea016ca010cb016aa010ab0168a0108b0104b000070000600001000ac00001000ac001130000700006,
  0x5100000014ac004ac010ac000ac00000014ac004ac010ac000ac0067001874008750170a000ac00000014ac004ac010ac000ac00470000000048c0108c0008c000000148c0048c0108c0008c00430,
  0x10840146a00007000060108400007000060108400e0a00007000060108400c0a00007000060108400a0a0000700006010840000700006000900108a0000600111000060000100006000ac0008c00006,
  0x4cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc004900108400007000060108400e0a00007000060108400c0a00007000060108400a0a000070000601084000070000600290,
  0x168a008cc008900000100006000cc0000100006000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc006900000100006000cc0000100006000cc00000014cc,
  0x8c000250008c0006001874008750170a000ac00040000010144a0124a1464812648000060010000100000060010000006000800002001ccc008cc0002001ccc008cc0002001ccc008cc0187400875,
  0x106c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c004700146a0126a0000600060000400002001c6c0186c0086c0002001c6c0186c0086c0002001874008750170a0008c00025,
  0x188c0088c00a5001854008550000601684000070000600176016ea0088c0002001c8c0188c0088c018540085500006016ea0188c0088c016ea0002001c8c00c8c0188c0088c008500006c000000046c,
  0x1264800006004cc00000014cc004cc000cc004d0000250002500025000250005300006002d00002500025000250002500025000d0000ac00000004ac010ac000ac004300188c0088c0002001c8c00c8c,
  0x6000cc0007400855000060170a0000100006016ca0144a0124a146481264800006004cc00000014cc004cc000cc006d00000100006000cc0000100006000cc0000100006016ca0144a0124a14648,
  0x2001ccc018cc008cc000060002001ccc008cc000060002000ccc018cc008cc0000600ad00002001ccc018cc008cc018540085500006016ea0002000ccc018cc008cc008d00000100006000cc00001,
  0x170a000ac00025000ac00025000ac0007400855000060170a000ac0170a00000004ac010ac000ac00000014ac004ac010ac000ac0063000025000ac00025000ac000c00002001ccc018cc008cc00006,
  0x4ec000ec004d0016840146a0000700006016840000700006016840104a00007000060168400e0a0000700006016840080a0000700006000d0000060025000006000740085500006016ca0000600051,
  0x6000ec0000100006000ec00000014ec000ec016840000700006004ec00000014ec004ec000ec006d00000100006000ec0000100006000ec00000014ec000ec016840000700006004ec00000014ec,
  0x250144a0124a14648126480000600040008540170a016ea016ca016aa0168a0017200007000060005300006000c00002001cec018ec008ec0085400006016ea0002000cec018ec008ec008d000001,
  0x2001c6c0186c0086c0002000c6c0186c0086c00a500146a0126a00e6a0e60800006000600006000060000400002001c8c0188c0088c0002001c8c0188c0088c0002001c8c0188c0088c0002000040,
  0x8c000000148c0048c0108c0008c004700002001c6c0186c0086c0002001c6c0186c0086c0002000c6c0186c0086c008500002001c6c0186c0086c0002001c6c0186c0086c0002001c6c0186c0086c,
  0x46c0106c0006c004300124a00006000510104a0000600051000060006000060000600004000060018540085500006016840000700006001760008c000000048c0108c0008c000000148c0048c0108c,
  0x1074000750184c008550170a016ea016ca016aa0168a0104a00007000060088c0002000c8c0188c0088c008500006c000000146c0006c000000146c0006c000000146c0046c0106c0006c000000146c,
  0x188c0088c0002000c8c0188c0088c00a500170a0006c0004001074000750184c008550170a016ea016ca016aa0168a0104a00007000060088c0002000c8c0188c0088c00a5000025016ea0088c0170a,
  0x14cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00470016ea008ac000520000600053000060005300006008500025000025,
  0x14cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000025000cc00000014cc000cc00000,
  0x46c0106c0006c004300144a000060002000040008540170a016ea016ca016aa0168a00007000060004000060008540170a016ea016ca0168a00a0a000070000600025000cc00000014cc000cc00000,
  0xcac018ac008ac000520000600a5000025000520000600025000520000600250016ea0088c0170a0002000c8c0188c0088c008500006c000000146c0006c000000146c0046c0106c0006c000000146c,
  0x188c0088c0002000c8c0188c0088c00a500170a0006c000000146c0006c00040000400002500052000060005300006002500088c0002000c8c0188c0088c00a500004000025008ac000520000600020,
  0x14cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00470000520000600250016ea0088c0002000c8c0188c0088c0085000025,
  0x14cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00025000cc00000,
  0x14cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00470000520000600060008540170a016ea016ca0168a00a0a000070000600000014cc000cc00025000cc00000,
  0xcc00000014cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00025000cc00000014cc000cc,
  0x8500006c000000146c0046c0106c0006c000000146c0046c0106c0006c004300144a0124a0000600020000400004000060008540170a016ea016ca016aa0168a000070000600000014cc000cc00025,
  0x14ac000ac01074000750170a00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00670016ea0088c0002000c8c0188c0088c,
  0x60168a000060007100000014ac000ac00000014ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0047000854000060170a000ac00000014ac000ac,
  0x75016aa0000600001000060000600855000060168a00006001000010000006000250000600006018540085500006016aa000060185400855000060168a00006001110011100006018540000600855,
  0x60002500025000450009000052000060005300006002500088c0002000c8c0188c0088c00a5000060000600006000060000250146a0126a146481264800006001000010000006001000000601074,
  0x14cc004cc010cc000cc0049000025016840080a00112000070000600025016ea000250004500290000250002501074000750442c016ea010ea016ca010ca016aa010aa0168a0080a0011200007,
  0x88c0000600000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0069000000014cc000cc00000014cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc,
  0x6008cc0088c00006000800000600ccc008cc0088c0000600a9000025008cc016e4010eb016ca016aa0168a0108b00e0a0000700006008cc0089000000014cc000cc00000014cc000cc0002500006,
  0x8500007400855000060170a0188c0088c0002000c8c0188c0088c00a500006c000000146c0006c000000146c0006c0004000040000800000100006008cc000060000100006008cc0088c0000600001,
  0xac00854000060170a000ac0170a00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00670016ea0088c0002000c8c0188c0088c,
  0x168a0000600071000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00470008540170a016ea016ca016aa0168a000070000600000014ac000ac00000014ac,
  0x1000060000600855000060168a00006001000010000006008940085500006016aa000060089400855000060168a00006001110000600111000060007100006000710000600854000060085500006,
  0x6000000014ac000ac00000014ac000ac0006000060000600006000060000010146a0126a14648126480000600060000010146a0126a146481264800006001000010000006010b4000b5016aa00006,
  0x48c0108c0008c004700170a0006c000000146c0006c000000146c0006c000000146c0006c000000046c0106c0006c000000146c0046c0106c0006c004300144a0124a0104a00006000400002000040,
  0x108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000000148c0008c000000148c0008c000000048c0108c0008c000000048c0108c0008c000000148c,
  0x16ea016ca016aa0168a00007000060085400006016ea018ac008ac016ea0002000cac018ac008ac00850000000148c0008c000000148c0008c000000148c0008c000000048c0108c0008c000000048c,
  0x400004000020000600004000040008540170a016ea016ca016aa0168a0144a00172000520000700006000530000600250018ac008ac0002000cac018ac008ac00a50008540170a
]
private def s1 : State := State.mk 4 2700480864047025022302147166485414052843770 11233403075637713075949835500632293753270021 3249234737760267351027 12635148 42971286966 58902371766 2363489084444036304931 292733975779082268 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5)]
private def w1 : List Nat := [
  0x168a0002001c8c0088c0002500006016ea0168a0088c00850000060015100151000060005100006000510006c000000046c0106c0006c000000146c0046c0106c0006c004300122a000060003100006,
  0x188c0088c0002000c8c0188c0088c00040000450000600025000060168a0104a10428000520000600025000060168a0124a124280005200006002500088c00a500089400855016ea016ca000060088c,
  0x600a5000025000060002500006000250000600250016ea016ca0088c0002001c8c0088c00001000060006c0000600006016ea0088c00850000060015100006000400002001c8c0088c0002000c8c,
  0x14ac004ac010ac000ac00000014ac004ac010ac000ac004700088c00a50000400002001cac008ac000060002000cac018ac008ac000060002000cac018ac008ac00006008940085500006016ea008ac,
  0xac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000025000ac0000100006000ac000010124a1242800006000ac00000004ac010ac000ac00000,
  0x25000060006c016ea016ca00006000400002001c8c0088c0002000c8c0188c0088c0002000c8c0188c0088c0006000025000ac0000100006000ac000010124a1242800006000ac00000004ac010ac,
  0x88c00a500089400855016ea016ca000060088c0168a0148400007000060088c00001000060088c0085000006001400014000006001400000600025000060006c016ea016ca00006001400014000006,
  0x10428000060014000140000060014000006001400000600025000060006c016ea016ca00006000400148400007000060088c0002000c8c0188c0088c0002000c8c0188c0088c0002500c6a0c60800006,
  0x40008540170a016ea016ca016aa0168a00007000060088c000250088c00a5000025016ea016ca0088c008540170a016ea016ca016aa0168a00007000060088c000010088c008500124a0104a12428,
  0x168a00007000060088c0002000c8c0188c0088c0104a10428000060002000c8c0188c0088c0124a1242800006000250088c0124a0104a1242810428000060002000c8c0188c0088c00a500000600040,
  0x16aa0168a00007000060088c000010088c0124a0104a1242810428000060002000c8c0188c0088c00850008540152a0150a014ea014ca014aa124291042900006008950085500006016ea016ca016aa,
  0x250124a124280005200006000250104a1042800052000060005100006000510000600250016ea016ca0088c008540152a0150a014ea014ca014aa124291042900006008950085500006016ea016ca,
  0x6001760006c00040000400004000040000250104a104280005200006000250124a124280005200006000250124a0104a1242810428000520000600040000250124a0104a12428104280005200006,
  0xa50008b400855016ea016ca008ac016840000700006008ac00025008ac016ca0002000cac018ac008ac008500008c000000048c0108c0008c000000148c0048c0108c0008c00630000060168400007,
  0x18ac008ac00020000250007200032000060002500072000320000600025000320000600230000250007200032000060002500072000320000600025000320000600030008ac0002000cac018ac008ac,
  0x8cc00855016ea016840000700006008cc0002000ccc018cc008cc00850016840c6090000700006000d60003200006000300023000040016840000700006008ac0002000cac018ac008ac0002000cac,
  0x170a00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00670008cc0002000ccc018cc008cc00a50008d400855016ea008cc0002500006008cc00006008cc0085410429,
  0x5300006000530000600250000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0047000074008550170a000ec00045000ec0007400855,
  0x8550170a00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00670008cc00060001530000700006000ec00045000ec0004000073000070000600053000060004500006,
  0x60005300006000530000600250000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0047000074008550170a000ec00045000ec00074,
  0x600040000250000600006008cc0002000ccc018cc008cc0002000ccc018cc008cc00060001530000700006000ec00045000ec00040008540170a016ea016aa0168a0000700006000530000600045,
  0x700006000ec00045000ec00065000ec00000004ec010ec000ec00000004ec010ec00000004ec010ec000ec00000014ec004ec010ec000ec00470008cc016ca0002000ccc018cc008cc0085000032,
  0x8cc016840000700006008cc0006000074008550170a000ec0168400c8b0000700006000ec00045000ec00074008550170a00000004ec010ec000ec00000014ec004ec010ec000ec006700168400c8b,
  0x530000600250000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00470008cc0002000ccc018cc008cc00a50008d400855016ea016ca,
  0x170a00000004ec010ec000ec00000014ec004ec010ec000ec00670016840000700006000ec00045000ec00040008540170a016ea016ca016aa0168a0000700006000530000600065000060005300006,
  0x6016840102a00007000060168400e0a00007000060168400c0a00007000060168400a0a00007000060009000006000d100006000710170a000ec016840000700006000ec00045000ec00065000ec,
  0x110c0010c000000050c0110c000000050c0110c0010c00490016840000700006016840102a00007000060168400e0a00007000060168400c0a00007000060168400a0a0000700006002900168400007,
  0x250090c0007400855016ea0007400855016ca0002000d0c0190c0090c00890000250010c000450010c000650010c000000050c0110c0010c00690000250010c000450010c000650010c000000050c,
  0x146a00e0a0000700006016840146a00c0a0000700006016840146a0080a0000700006000b000006000510146a00006000740085500e6a0e608000060007100006000c0000c000074008550000600080,
  0x6016840146a0102a0000700006016840146a00e0a0000700006016840146a00c0a0000700006016840146a0080a0000700006002b0016840146a0000700006016840146a0102a000070000601684,
  0x10c000000150c0050c0110c0010c006b00168400007000060010c00006000250010c000650010c000000050c0110c0010c000000050c0110c000000150c0050c0110c0010c004b0016840146a00007,
  0x720000600065000720000600070000060025000006000a00002001d0c0090c0007400855016ea0007400855016ca0002000d0c0190c0090c008b00168400007000060010c00006000250010c00065,
  0xe6080000600060000600004000040000010144a0124a14648124280000600040008540170a016ea016ca016aa0168a0146a001720000700006000530000600053000060006000065000720000600065,
  0x85010429000750e609000f6016840c6090000700006000d60002000040016840000700006008cc0002000ccc018cc008cc0002000ccc018cc008cc0006000060000600006000074008550146a00e6a,
  0x25000045008ac0002000cac018ac008ac00a50016840108b00e8b00c0a0000700006008ac00025008ac016840108b00e8b0000700006016840108b00e8b0000700006008ac0002000cac018ac008ac,
  0x85410429008550004000025008ac0002000cac018ac008ac0002000cac018ac008ac00040016e4010eb016ca016aa0168a0108b00e8b000070000600053000060168400e8b00007000060005300006,
  0x2000c8c0188c0088c0002500006016ea0168a0088c00850000060013100131000060005100006000510006c000000046c0106c0006c000000146c0046c0106c0006c004300142a000060002000020,
  0xc8c0188c0088c0002001c8c0088c0002000c8c0188c0088c000400004500006000450000600025000060168a0144a144280005200006002500088c00a500089400855016ea016ca000060088c0168a,
  0x88c0168400e8b0142a00007000060088c0085000001000060172a0152a0170a016ea016ca016aa0168a0142a0000700006000250152a000250002500250000060006c016ea016ca000060004000020,
  0x16ca0168a0128a00a0a00007000060012000006000750202c0172b016ea016ca016aa0168a0128a000070000600090000060012000120001200000600040016840142a00007000060002000c8c0188c,
  0x12000006000750202c0172b016ea016ca016aa0168a0128a00e0a00007000060012000006000750202c0172b016ea016ca016aa0168a0128a00c0a00007000060012000006000750202c0172b016ea,
  0x16ea016ca016aa0168a0128a00007000060029000074008550202c0172b016ea016ca016aa0168a0128a0142a00007000060012000006000750202c0172b016ea016ca016aa0168a0128a0000700006,
  0x106c000750240c0200c0172b016ea016ca016aa0168a0128a00c0a0000700006000000106c000750240c0200c0172b016ea016ca0168a0128a00a0a0000700006000000106c000750240c0200c0172b,
  0x48c0108c0008c00490000000106c000750240c0200c0172b016ea016ca016aa0168a0128a0000700006000000106c000750240c0200c0172b016ea016ca016aa0168a0128a00e0a000070000600000,
  0x8c000000148c0048c0108c0008c000000148c0048c0108c0008c00690000250008c000450008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c000000148c,
  0x600c8c0088c00001000060088c00001000060088c0185400855000060168a00e6a00c6a0e6080c608000060088c00890000250008c000450008c000000048c0108c0008c000000148c0048c0108c,
  0xc8c0188c0088c00850000060004000040000250088c000250088c00a5000025016ea016ca0088c000010088c008500144a0104a1442810428000060012000120001200000600120000060008000001,
  0x104a104280000600051000060089400855000060168a0000600131001310000600051016ea016ca0088c0002000c8c0188c0088c0104a1042800006000010088c0144a0104a14428104280000600020,
  0x188c0088c00a5000040000250144a0104a144281042800006001200012000120000060168400007000060089400855000060168a000060012000120016840000700006000250144a144280000600025,
  0x14ac004ac010ac000ac004700000600025000060006c016ea016ca000060007100006000510088c0002000c8c0188c0088c0144a1442800006000250088c0144a0104a1442810428000060002000c8c,
  0x14ac004ac010ac000ac0067000045000ac0000100006000ac00e6a00c6a0e6080c608000060000100006000ac00e6a00c6a0e6080c6080000600000014ac004ac010ac000ac00e6a0e6080000600000,
  0x45016840128a00a0a0000700006000450004500045000b00000100006000ac00e6a00c6a0e6080c6080000600000014ac004ac010ac000ac00e6a0e6080000600000014ac004ac010ac000ac00000,
  0x144a1442800006000cc00000014cc004cc000cc00000014cc004cc000cc006b0000010104a1042800006000cc000250144a1442800006000cc00000014cc004cc000cc00000014cc004cc000cc004b0,
  0x16ca0000600ab0000a0000a0000a0000a0000a000006002b00002000ccc018cc008cc0000100006016ca00e6a0e60800006008cc0002000ccc018cc008cc008b0000010104a1042800006000cc00025,
  0xccc018cc008cc000ac0006c016ea016ca000060002000ccc018cc008cc000ac0006c016ea016ca000060000100006008cc000ac0006c016ea016ca000060002000ccc018cc008cc000ac0006c016ea,
  0x88c0104a104280000600040000250144a0104a14428104280000600060000600006500e6a00c6a0e6080c608000060006000045000ac0000100006000ac00e6a00c6a0e6080c60800006000a000020,
  0x10ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac006700088c016ca0002000c8c0188c0088c0085000006016840000700006001760006c0004000040000400002000c8c0188c,
  0x10ac000ac00000014ac004ac010ac000ac0047000074008550170a000ac00045000ac000010000600006000ac00006000ac00074008550170a00000004ac010ac000ac00000004ac010ac00000004ac,
  0x60005300006000530000600a50016c4010cb016aa0168a00c8b0000700006000530000600045000060005300006000530000600250000ac00000004ac010ac000ac00000004ac010ac00000004ac,
  0x2000c8c0188c0088c00a500089400855016ea016ca0088c0002000c8c0188c0088c0006000045000ac000010000600006000ac00006000ac00040000530000600053000060002000ccc018cc008cc,
  0x6000ac000060004500006000450126a00e6a0e608000060000600111000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac004700088c,
  0xac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000045000ac000010000600006000ac00006000ac00100001000000600045,
  0xac000010000600006000ac00006000ac0004001704016ea016ca010cb016aa0168a0108b000070000600053000060168400007000060005300006000530000600250000ac0170a00000004ac010ac,
  0x7000060168400e0a00007000060168400c0a00007000060168400a0a0000700006000900126a000060007100006000740085500e6a0e6080000600071000060007100006000710170a000ac00045,
  0x18cc008cc00890016840000700006016840102a00007000060168400e0a00007000060168400c0a00007000060168400a0a000070000600290016840142a0000700006016840000700006016840102a,
  0x60005300006000530000600250000cc00000004cc010cc000cc00000004cc010cc00000004cc010cc000cc004900002000ccc018cc008cc0007400855016ea0007400855016ca0002001ccc00ccc,
  0x530000600250000cc00000004cc010cc000cc00000004cc010cc00000004cc010cc000cc0069000025000cc0000100006000cc00006000cc000400168400172000070000600053000060168400007,
  0x6000530000600053000060168400007000060025000006000d1000060008000025000cc0000100006000cc00006000cc000400168400172000070000600053000060168400007000060005300006,
  0x16840000700006016840102a00007000060168400e0a00007000060168400c0a00007000060168400a0a0000700006000900088c00006000d100006000d100006000400168400172000070000600053,
  0x4cc010cc000cc00000004cc010cc000cc00490016840000700006016840102a00007000060168400e0a00007000060168400c0a00007000060168400a0a000070000600290016840142a0000700006,
  0x8cc0089000025000cc00120000cc00045000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc0069000025000cc00120000cc00045000cc00000004cc010cc000cc00000,
  0x6000900126a00006000c0000c0000740085500006000c0000740085500006000740085500006000800002001ccc00ccc018cc008cc0007400855016ea0007400855016ca0002001ccc00ccc018cc,
  0x60168400c0a00007000060168400a0a000070000600290016840142a0000700006016840000700006016840102a00007000060168400e0a00007000060168400c0a00007000060168400a0a00007,
  0x4cc010cc000cc004900002001ccc00ccc018cc008cc0007400855016ea0007400855016ca0002001ccc00ccc018cc008cc00890016840000700006016840102a00007000060168400e0a00007,
  0xcc0069000040016840142a001720000700006000010000600001000060000100006000010000600250000cc0000100006000cc00006000cc00065000cc00000004cc010cc000cc00000004cc010cc,
  0x16840142a001720000700006000010000600001000060000100006000010000600250000cc0000100006000cc00006000cc00065000cc00000004cc010cc000cc00000004cc010cc00000004cc010cc,
  0x16840000700006016840102a00007000060168400e0a00007000060168400c0a00007000060168400a0a00007000060009000006000d10126a00006000740085500e6a0e60800006000600008000040,
  0x4cc010cc00000004cc010cc000cc00490016840000700006016840102a00007000060168400e0a00007000060168400c0a00007000060168400a0a000070000600290016840142a0000700006,
  0x100006000cc00006000cc00065000cc00000004cc010cc000cc00000004cc010cc00000004cc010cc000cc0069000025000cc0000100006000cc00006000cc00065000cc00000004cc010cc000cc,
  0xe0a00007000060168400c0a00007000060168400a0a00007000060009000006000800002001ccc00ccc018cc008cc0007400855016ea0007400855016ca0002000ccc018cc008cc0089000025000cc,
  0x16840000700006016840102a00007000060168400e0a00007000060168400c0a00007000060168400a0a000070000600290016840142a0000700006016840000700006016840102a000070000601684,
  0x4cc010cc000cc00000004cc010cc00000004cc010cc000cc0069000025000cc0000100006000cc00006000cc00065000cc00000004cc010cc000cc00000004cc010cc00000004cc010cc000cc00490,
  0xc0000c0000740085500006000800002001ccc00ccc018cc008cc0007400855016ea0007400855016ca0002000ccc018cc008cc0089000025000cc0000100006000cc00006000cc00065000cc00000,
  0x2000c8c0188c0088c0006000060000600006000074008550126a00e6a0e6080000600060000600007400855000b400075000d60126a00006000740085500e6a0e6080000600071000060006000060,
  0x20000400002000c8c0188c0088c0002500006000060088c
]
private def s2 : State := State.mk 4 2700480864046866565977118636684326788616442 11233403075637713037254764539998420871458565 3249234737760267351027 12635148 42971282870 58902371766 2363489084444036304931 292733975779082268 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5)]
private def w2 : List Nat := [
  0x4500006016ea0168a0088c00850000060011100111000060005100006000510006c000000046c0106c0006c000000146c0046c0106c0006c004300142a0122a000060001800018000310000600051,
  0x108a00c0a0000700006016e4016ca0168a0108a00a0a0000700006016e4016ca016aa0168a0108a0000700006000900088c00a500185400855016ea016ca000060088c0168a0002000c8c0188c0088c,
  0x168a0108a000070000600290016e4016ca016aa0168a0108a0142a0000700006016e4016ca016aa0168a0108a0000700006016e4016ca016aa0168a0108a00e0a0000700006016e4016ca016aa0168a,
  0x16ca016aa0168a0108a0000700006016e4016ca016aa0168a0108a00e0a0000700006016e4016ca016aa0168a0108a00c0a0000700006016e4016ca0168a0108a00a0a0000700006016e4016ca016aa,
  0xac00690000010124a1242800006000ac000010144a1442800006000ac00000004ac010ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00490016e4,
  0xc6a0c60800006008ac00890000010124a1242800006000ac000010144a1442800006000ac00000004ac010ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac,
  0x850000060006c00006000400002000c8c0188c0088c0002000c8c0188c0088c0002001c8c0088c00080000010000600cac008ac0004500006016ea0168a008ac0000100006008ac00025000060168a,
  0x2000c8c0188c0088c0002001c8c0088c0004000025000060005300006000250150a00006002500088c00a5000025016ea016ca0088c0002000c8c0188c0088c000250c6090085500006016ea0088c,
  0x16aa0168a0108a00c0a000070000601704016ea016ca0168a0108a00a0a000070000601704016ea016ca016aa0168a0108a00007000060009000006001000010000006000400002000c8c0188c0088c,
  0x7000060029001704016ea016ca016aa0168a0108a0142a000070000601704016ea016ca016aa0168a0108a000070000601704016ea016ca016aa0168a0108a00e0a000070000601704016ea016ca,
  0x1704016ea016ca016aa0168a0108a00e0a000070000601704016ea016ca016aa0168a0108a00c0a000070000601704016ea016ca0168a0108a00a0a000070000601704016ea016ca016aa0168a0108a,
  0x450008c000450008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c0049001704016ea016ca016aa0168a0108a0000700006,
  0x168a00e6a00c6a0e6080c608000060088c00890000450008c000450008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00690,
  0x10000006000800016000006000750006c0168a00e6a00c6a0e6080c6080000600c8c0088c00001000060088c0000100006000750006c016ca0168a00e6a0e608000060088c00001000060085500006,
  0x850000060004000040000400002500052000060005300006002500088c000250088c00a5000025016ea016ca0088c0002500006016ca0088c008500144a0124a144281242800006001000010000006,
  0x4ac010ac000ac00000014ac004ac010ac000ac00670016ea016ca0088c0002000c8c0188c0088c0124a12428000060002500006016ea0088c0144a0124a1442812428000060002000c8c0188c0088c,
  0xac000010124a1242800006000ac000010144a1442800006000ac00140000ac008950106c000750170a00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac,
  0x10124a1242800006000ac000010144a1442800006000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0047000854000060170a,
  0x100000250006c00006018540085500006016ca000060011100006018540085500006016aa000060185400855000060168a0000600071000060185400855000060168a0000600111001110000600051,
  0xa500006000040000250144a0124a14428124280000600100001000000600025000060006c00006000250150a000060006c0000600855000060168a000060010000025000060006c000060006000060,
  0x60108400e0a00007000060108400c0a00007000060108400a0a0000700006010840000700006000900108a00006001110088c000250088c0144a0124a1442812428000060002000c8c0188c0088c,
  0xac00000014ac004ac010ac000ac004900108400007000060108400e0a00007000060108400c0a00007000060108400a0a000070000601084000070000600290010840142a00007000060108400007,
  0x4ac010ac000ac00000014ac004ac010ac000ac00690000250124a1242800006000ac000250144a1442800006000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac,
  0x6008ac008940106c000750168a00e6a00c6a0e6080c60800006008ac00890000250124a1242800006000ac000250144a1442800006000ac00000004ac010ac000ac00000014ac004ac010ac000ac,
  0x25000060006c0000600080008940106c000750168a00e6a00c6a0e6080c6080000600cac008ac008940106c00075016ea0168a00c6a0c60800006008ac008940106c00075016ca0168a00e6a0e608,
  0x600071000060005100006016840000700006001760006c0004000040000400002000c8c0188c0088c0124a12428000060002000c8c0188c0088c0144a14428000060010000100000060010000006,
  0xac0067000045000ac000010000600006000ac00006000ac000010000600006000ac00006000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac004700088c00a50,
  0x45000ac000010000600006000ac00006000ac000010000600006000ac00006000ac0170a00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac,
  0x700006000020000600290016840142a00007000060168400007000060168400007000060168400e0a00007000060168400c0a000070000600002000060009000006000d100006000710170a000ac,
  0x6000cc0002500006000cc00006000cc00000004cc010cc000cc00000004cc010cc00000014cc004cc010cc000cc004900168400007000060168400007000060168400e0a00007000060168400c0a,
  0x8cc0089000025000cc0000100006000cc00006000cc0002500006000cc00006000cc00000004cc010cc000cc00000004cc010cc00000014cc004cc010cc000cc0069000025000cc0000100006000cc,
  0x600002000060009000006000d100006000740085500e6a0e60800006000c0000c0000740085500006000800002000ccc018cc008cc0007400855016ea0007400855016ca0002001ccc00ccc018cc,
  0x106a00007000060168400e0a00007000060168400c0a0000700006000020000600290016840142a0000700006016840000700006016840106a00007000060168400e0a00007000060168400c0a00007,
  0x10cc000cc0069000025000cc0000100006000cc00006000cc0000100006000cc00006000cc00000004cc010cc000cc00000004cc010cc00000014cc004cc010cc000cc0049001684000070000601684,
  0x855016ea000740085500caa0002000ccc018cc008cc0089000025000cc0000100006000cc00006000cc0000100006000cc00006000cc00000004cc010cc000cc00000004cc010cc00000014cc004cc,
  0x16840142a0000700006016840000700006016840106a00007000060168400e0a00007000060168400c0a00007000060168400a0a00007000060009000006000800002001ccc00ccc018cc008cc00074,
  0x4cc010cc000cc00000004cc010cc00000014cc004cc010cc000cc00490016840000700006016840106a00007000060168400e0a00007000060168400c0a00007000060168400a0a000070000600290,
  0x16ca0002000ccc018cc008cc0089000025000cc00025000cc00045000cc00000004cc010cc000cc00000004cc010cc00000014cc004cc010cc000cc0069000025000cc00025000cc00045000cc00000,
  0x8500002000c8c0188c0088c0002000c8c0188c0088c0002500006000060088c000600006000060000c0000c0000740085500006000800002001ccc00ccc018cc008cc0007400855016ea0007400855,
  0x14ac004ac010ac000ac0067000025000ac000010000600006000ac00006000ac000740085500006000ac00000004ac010ac000ac00000004ac010ac00000014ac004ac010ac000ac004700088c016ca,
  0xc8c0188c0088c0006000074008550170a000ac00025000ac000010000600006000ac00006000ac00074008550170a00000004ac010ac000ac00000004ac010ac00000014ac004ac010ac000ac00000,
  0x4ac010ac000ac0067000025000ac0000100006000ac00006000ac01704010ea010ca010aa0104a0000600000004ac010ac000ac00000014ac004ac010ac000ac0047000855016ea016ca0088c00020,
  0x8c0047000c6a0c608000060004000060016840104b000070000600025000ac0000100006000ac00006000ac00113000070000600000004ac010ac000ac00000014ac004ac010ac000ac00000014ac,
  0x48c0108c0008c00670018540085500e6a0e60800006018540085500e6a0e6080000600001000060008c000060008c0085500e6a0e60800006000000048c0108c0008c00006000000148c0048c0108c,
  0x6000074008550170a0008c018540085500e6a0e60800006018540085500e6a0e60800006008540170a00e6a0e60800006000000048c0108c0008c00006000000148c0048c0108c0008c000000148c,
  0x4ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0047000855016ea016ca0088c0002000c8c0188c0088c0002000c8c0188c0088c00850000060005100006000600006000060,
  0x14ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000025000ac00025000ac000250150a00006000ac00006000ac00000014ac,
  0x6000450004500006000450009000006002500170a0088c0002000c8c0188c0088c00a500006001704016ea016ca016aa0168a0108b0104b000070000600025000ac00025000ac001130000700006,
  0x14cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00490000450168400a0a0080a00112000070000600045000450029000045000450168400a0a0080a0011200007,
  0x600000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00690000010124a124280005200006000cc000010144a144280005200006000cc0002500006000cc00006,
  0x8cc0007400855016ca016840108b00e8b00c8b00e6a00c6a0e6080c608000070000600ccc008cc00890000010124a124280005200006000cc000010144a144280005200006000cc0002500006000cc,
  0x16ca016aa0168a0108b0000700006000530000600080000800000600ccc008cc00006000800000600ccc008cc000060000100006008cc00006000800000600ccc008cc0000600a90000010000600ccc,
  0x16ca0088c0002000c8c0188c0088c0124a12428000060007400855016ea0002000c8c0188c0088c008500170a0104a00006000400002000c8c0188c0088c0002000c8c0188c0088c0004001704016ea,
  0x14cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0047000006002500088c0002000c8c0188c0088c00a5000854016ea,
  0x14cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00670000250124a124280005200006000cc000250144a144280005200006000cc,
  0x14ec004ec000ec00000014ec004ec000ec004b00124a12428000520000600051000250124a124280005200006000cc000250144a144280005200006000cc00000014cc000cc00000004cc010cc000cc,
  0x14ec000ec00000014ec000ec016840000700006004ec00000014ec004ec000ec00000014ec004ec000ec006b000025000ec00000014ec000ec00000014ec000ec016840000700006004ec00000,
  0x100006008ec00006000a00000600cec008ec0000600ab0000a0000a0000a0000a0000a0000a0000a0000b0000060007400855016ea0007400855016ca000010000600cec008ec008b000025000ec,
  0x142a0000700006004ec00000014ec004ec000ec00000014ec004ec000ec004b00144a144280005200006000a0000a00000600cec008ec00006000a00000600cec008ec000060000100006008ec00006,
  0x8b000000014ec000ec00025000ec00000014ec000ec016840142a0000700006004ec00000014ec004ec000ec00000014ec004ec000ec006b000000014ec000ec00025000ec00000014ec000ec01684,
  0x6008ec00006000a00000600cec008ec0000600ab0000a0000a0000a0000a0000a0000a0000a0000b000006000010000600cec008ec0007400855016ea0007400855016ca000010000600cec008ec,
  0x88c0144a144280000600040008540170a016ea016ca016aa0168a0000700006000530000600060000a0000a00000600cec008ec00006000a00000600cec008ec000060000100006008ec0000600001,
  0x142a00052000070000600053000060005300006002500088c016ea0002000c8c0188c0088c008500144a0124a144281242800006000400002000c8c0188c0088c0124a12428000060002000c8c0188c,
  0x168a0142a00052000070000600053000060005300006002500088c0002000c8c0188c0088c00a500002500855016ea016ca0088c000400005300006000530000600a50016e4016ca016aa0168a00e8b,
  0x88c00a5000854016ea016ca0088c0007400855016ca0002000c8c0188c0088c008500170a0144a0124a0104a1442812428000060004000040000250170a0088c00040008540170a016ea016ca016aa,
  0x104a0000600051000060005100006000200002000040000400004000040008540170a016ea016ca016aa0168a0142a00e0a00052000070000600053000060005300006002500088c0002000c8c0188c,
  0x16aa0168a0104a00007000060088c0002000c8c0188c0088c008500006c000000146c0006c000000146c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c004300124a0000600051,
  0x8ac000520000600a50002500170a0006c00040000450170a016ea016ca016aa0168a0104a00007000060088c0002000c8c0188c0088c00a5000025016ea016ca0088c0170a000450170a016ea016ca,
  0x14cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00470016ea016ca008ac0005200006000530000600053000060085000053000060002000cac018ac,
  0x25000cc00000014cc000cc00000014cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0067000025000cc00000014cc000cc,
  0x16ca008ac00052000060005300006008500188c0088c0002000c8c0188c0088c00a50008540170a016ea016ca016aa0168a00007000060004000060008540170a016ea016ca016aa0080a0000700006,
  0x250016ea016ca0088c0170a0002000c8c0188c0088c008500006c000000146c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c004300144a0000600020000400004000025016ea,
  0xc208000060003100052000060005300006002500088c0002000c8c0188c0088c00a500004000025008ac00052000060002000cac018ac008ac000520000600a50000250005200006000250005200006,
  0x52000060002000cac018ac008ac000520000600a50016ea016ca0088c0002000c8c0188c0088c008500170a0006c000000146c0006c000400004000020000250142a1442810428000060002500c2a,
  0x4cc010cc000cc0067000000014cc000cc00025000cc00000014cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc0047000052000060025000025018ac008ac,
  0x60008540170a016ea016ca016aa0080a000070000600000014cc000cc00025000cc00000014cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc,
  0x10cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00025000cc00000014cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc004700005200006,
  0x60005300006002500188c0088c0002000c8c0188c0088c00a500004000060008540170a016ea016ca016aa0168a000070000600000014cc000cc00025000cc00000014cc000cc00000014cc004cc,
  0x88c0002000c8c0188c0088c008500006c000000146c0046c0106c0006c000000146c0046c0106c0006c004300144a0124a00006000200004000040008540170a016ea016ca016aa0168a0005200007,
  0xac0047000854000060170a000ac00000014ac000ac00000014ac000ac01074000750170a00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00670016ea016ca,
  0x250002500025000250002500090000060185400855000060168a0000600111001110000600071000060003100000014ac000ac00000014ac000ac00000014ac004ac010ac000ac00000004ac010ac,
  0xcc0069000000014cc000cc00000014cc000cc00000014cc004cc000cc00000014cc004cc000cc0185400855000060168a004cc000cc00490000250002500025000250002500053000060029000025,
  0x8cc0002000ccc018cc008cc0002000ccc018cc008cc0089000000014cc000cc00000014cc000cc00854000060170a00000014cc004cc000cc00000014cc004cc000cc0085400006010aa0168a004cc,
  0x16ca00006000400002001ccc008cc00052000060002000ccc018cc008cc0005200006000530000600a500008000052000060008000052000060025000001018cc008cc018540085500006016ea018cc,
  0x126a14648126480000601854000060085500006016ca0000600100001000000600100000060107400075016ca000060000600001000060000600855000060168a000060010000100000060085400006,
  0x10cc000cc00000014cc004cc010cc000cc0063000052000060005300006002500088c0002000c8c0188c0088c00a500006000020000250142a0122a144281242800006000600006000060000250146a,
  0x16aa0168a0144a00007000060004500045000700000600045000060004500006000300023001704016ea016ca016aa0168a0000700006000cc00000014cc000cc00000014cc000cc00000014cc004cc,
  0x60010c000000150c0010c000000150c0010c000000150c0050c0110c0010c000000050c0110c0010c00470008540170a016ea016ca0144a000070000600045000740184c008550170a016ea016ca,
  0xc8c0188c0088c008500006c000000146c0006c000000146c0006c0004000040000200004500045016ca00020008540170a016ea016ca00007000060006001704016ea016ca016aa0168a0144a00007,
  0x70000600000014ac000ac00000014ac000ac00854000060170a000ac0170a00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00670016ea016ca0088c00020,
  0x2500025000250002500090000060089400855000060168a0000600111001110000600071000ac00000014ac004ac010ac000ac00000004ac010ac000ac00470008540170a016ea016ca016aa0168a,
  0x85400006010aa0168a004cc000cc0069000000014cc000cc00000014cc000cc00000014cc004cc000cc0089400855000060168a004cc000cc004900002500025000250002500053000060029000025,
  0x60008000052000060025000025018cc008cc008940085500006016ca018cc008cc0002000ccc018cc008cc0089000000014cc000cc00000014cc000cc00854000060170a00000014cc004cc000cc,
  0x25000060000600025000060000600855000060168a0000600100000250000600006000400002000ccc018cc008cc00052000060002000ccc018cc008cc0005200006000530000600a500008000052,
  0x700006000530000600250000060170a0188c0088c0002000c8c0188c0088c00a500006000000014ac000ac00000014ac000ac0006000060000250146a0126a146481264800006001000010000006,
  0x146c0006c000000046c0106c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c004300144a0124a0104a000060004000020000400004001704016ea016ca016aa0168a00052,
  0x670000000148c0008c000000148c0008c000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c004700170a0006c000000146c0006c000000146c0006c,
  0x2000cac018ac008ac00850000000148c0008c000000148c0008c000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c,
  0x16aa0168a0144a00172000520000700006000530000600250018ac008ac0002000cac018ac008ac00a50008540170a016ea016ca016aa0168a0000700006000740085500006016ea018ac008ac016ea,
  0x400004000040000400004000020000600004000040008540170a016ea016ca
]
private def s3 : State := State.mk 4 6884592847544466635893557140430761492566266 15414793465138462045579861531415096804290309 3286119218691251844083 12635148 44028214710 50312469942 2363489084444036304931 292733975779082268 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5)]
private def w3 : List Nat := [
  0x450004500045000450004500250000060006c0000600051001110006c000000046c0106c0006c000000146c0046c0106c0006c00430000060007100c2a0c208000060003100a2a0a2080000600031,
  0x124a000060002001c8c00c8c0188c0088c008500000600040016840144b000070000600855016ea0088c0168400007000060188c0088c0000100855016ea0188c0088c0002000c8c0188c0088c00850,
  0x1c8c00c8c0188c0088c00a50000010124a000060144b00855016ea0088c00001000060188c0088c0124a00006000010000600855016ea0188c0088c0144a0124a000060002000c8c0188c0088c0144a,
  0x40000400004000040000250188c0088c0124a0000600001000060188c0088c0144a000060002001c8c0088c000250188c0088c0144a0124a000060002000c8c0188c0088c0144a0124a0000600020,
  0x168400007000060088c0168400e8b000070000600855016ea0188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c008500006c001000010000006001000000600025000060006c00006,
  0xcc00000004cc010cc000cc0047000006000530000600053000060005300006002500188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c00a5001684000070000600855016ea0088c,
  0x60000100006000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0067001744016ea016ca016aa0168a0000700006000cc0000100006000cc00000004cc010cc,
  0x142a144290000600151001560006c00040008540174a016ea016ca016aa0168a00007000060088c000010000600006000060188c0088c00040000600000200006000cc016e4016ca016aa0168a00007,
  0x104a000060002001c8c00c8c0188c0088c00850000060168400e8b0e6090e2090000700006018550146a0168400e8b0e6090e2090000700006010750144a146490168400e8b0e609000070000600855,
  0xc8c0188c0088c0124a0104a000060002001c8c00c8c0188c0088c00a500148400e0a00007000060088c014840000700006000250188c0088c016ea0124a0104a000060002000c8c0188c0088c0124a,
  0x126a0106a00e6a0e6080000600020000740085500140000060014000006000450000600006000400148400007000060088c001000188c0088c0124a00006000250188c0088c0124a0104a0000600020,
  0x6000530000600250016ca0088c0002000c8c0188c0088c008500006c000000046c0106c0006c000000146c0046c0106c0006c004300122a00006000310102a00006000600006001854008550146a,
  0x16ea016ca016aa0168a00007000060088c00040016c4014cb016aa0168a0000700006008ac0000600053000060005300006000530000600a50016c4014cb016aa0168a0000700006000530000600053,
  0xcc00000004cc010cc000cc0047000006000530000600053000060005300006002500088c0002000c8c0188c0088c00a5001744016ea016ca016aa0168a000070000600855016ea016ca0088c01744,
  0x4cc010cc000cc00000014cc004cc010cc000cc0067001744016ea016ca016aa0168a0000700006000cc00001000060124a124280005200006000cc00000004cc010cc000cc00000004cc010cc,
  0x7000060088c0002000c8c0188c0088c00040000600000200006000cc016c4016aa0168a000070000600001000060124a124280005200006000cc00000004cc010cc000cc00000004cc010cc000cc,
  0x6000710003200006000300023001744016ea016ca016aa0168a00007000060008c000000048c0108c0008c000000148c0048c0108c0008c006300006c00040008540174a016ea016ca016aa0168a,
  0x855016ea0002001ccc008cc0002001ccc00ccc018cc008cc00850000060168400c0a0015200007000060085500e6a0e608000060007100c6a00006000710000600071016840c6090000700006000d6,
  0xec00025000ec00000004ec010ec000ec00470008cc0002001ccc008cc0002001ccc00ccc018cc008cc00a5000854016ea00006008cc0007400855000060168400e8b00c0a001520000700006008cc,
  0x2900168400c0a00007000060168400c0a00007000060168400c0a00007000060168400e0a00c0a00007000060168400c0a00a0a000070000600090000060005100025000ec00670001530000700006,
  0x110c000000050c0110c0010c000000050c0110c0010c004900168400c0a00007000060168400c0a00007000060168400e0a00c0a00007000060168400c0a00007000060168400c0a00a0a0000700006,
  0x1d0c00d0c0190c0090c008900000100006000060010c000250010c000000050c0110c0010c000000050c0110c0010c006900007400855000060010c0000100006000060010c000250010c000000050c,
  0x2000ccc018cc008cc0002001ccc00ccc018cc008cc00060000400004000040000010124a0104a1242810428000060008000074008550000600153000070000600855016ea0002001d0c0090c00020,
  0x10cc000cc0047000006016840146b0015200007000060085500e6a0e6080000600074008550146a0000600040000400004000040000010124a0104a12428104280000600074008550000600051008cc,
  0x190c0090c0085000072000060007100006000730000600000004ec010ec000ec00006006700007001684001520000700006000cc0000600074008550146a0000600000004cc010cc000cc00000004cc,
  0x510090c0002001d0c00d0c0190c0090c00a50008540174a016aa0168a00e0a000070000600074008550000600002000060090c00855000060168400e0a000d200007000060090c0002001d0c00d0c,
  0x7400855000060002001d0c00d0c0190c0090c0004000040000010124a0104a124281042800006000740085500006000510090c0004000040000010124a0104a124281042800006000740085500006,
  0x60085500e6a0e608000060007100c6a000060006000060008540174a016ea016ca016aa0168a000070000600074008550000600074008550146a000060006000074008550146a000720000600040,
  0x600000004cc010cc000cc006700168400c0a001520000700006000cc0000600074008550146a0000600000004cc010cc000cc00000004cc010cc000cc0047000006016840146b00c0a0015200007,
  0x16aa0168a00c0a0000700006000740085500006001530000700006008ec00855016ea0002001cec008ec0002000cec018ec008ec0002001cec00cec018ec008ec00850000060007100074008550146a,
  0x60085500006000900000600065000060006500006000650000600250000720000600070008ec0002001cec008ec0002000cec018ec008ec0002001cec00cec018ec008ec00a50008540174a016ea,
  0x400054c0014c0069000001000060014c000250014c000400054c0014c000400054c0014c0049000025000010000600855000060002500006000250000600290000740085500006000250002500001,
  0x530000600053000060005300006000530000600a90000740085500006000010000600855000060002001d4c0094c0002000d4c0194c0094c0089000001000060014c000250014c000400054c0014c,
  0x60002500290000740085500006000250002500025000900000600065000060006500006000650000600250000720000600040008540174a016ea0168a00c0a00a0a0000700006000800005300006,
  0x1000060014c000250014c000400054c0014c000400054c0014c0069000001000060014c000250014c00053000060054c000400054c0014c00490000250168400c0a0080a000f2000070000600025,
  0xe0a00c0a0000700006000800005300006000530000600053000060005300006000530000600a900007400855000060168400c0a000f200007000060002001d4c0094c0002000d4c0194c0094c00890,
  0xc0a001520007200007000060007400855000060007200006000740085500006000720000600070008ec0002001cec00cec018ec008ec000600007400855000720000600040008540174a016aa0168a,
  0x8cc0002000ccc018cc008cc0085000c6a0c608000060006000074008550146a00006016840146b0015200007000060085500e6a0e60800006000600006000074008550146a00006000400006001684,
  0x8cc00074008550146a00006008cc0002001ccc008cc0002000ccc018cc008cc00a5000854016ea00006008cc0007400855000060146400c0a14469001520000700006008cc00855016ea0002001ccc,
  0x3200006000600006000074008550146a00e6a0e6080000600040017440152a0150a016ea016ca016aa014aa0168a0148a00c0a0015200007000060085500e6a0e60800006008cc0002000ccc018cc,
  0x4ec010ec000ec00670016c4016aa0168a0000700006000ec00025000ec00000004ec010ec000ec00000004ec010ec00000004ec010ec000ec00470008cc016ca0002000ccc018cc008cc00850,
  0x4ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc00a5000854016ea016ca00006008cc00140008cc0000600060000740085500006000ec00074008550000600025000ec,
  0xe60800006000710000600071000060007100006000ec00140000ec0000600045000ec00000004ec010ec000ec00670016c4016aa0168a0000700006000ec00045000ec00000004ec010ec000ec00000,
  0xe6a0e6080000600060000c0000c00007400855000060004000c84000070000600053000060005300006000530000600053000060168400c8a00007000060025000006000d100006000740085500e6a,
  0x16840146a00a0a000070000600290016840146a0000700006016840146a00e0a0000700006016840146a00c0a0000700006016840146a00a0a00007000060009000006000510146a000060007400855,
  0x10c00690001400010c000250010c000000050c0110c0010c000000050c0110c000000050c0110c0010c00490016840146a0000700006016840146a00e0a0000700006016840146a00c0a0000700006,
  0x65000720000600065000720000600070000060025000006000800002001d0c0090c0007400855016ea0007400855016ca0002000d0c0190c0090c00890001400010c000250010c000000050c0110c,
  0x74008550146a00e6a0e60800006000600004000040000010124a0104a1242810428000060004000854016ea016ca016aa0168a0146a00007000060005300006000530000600060000650007200006,
  0x136000250e6090085510429001160000600071016c4016aa0168a0c6090000700006000d6000200004000854016ea016ca016aa0168a0000700006008cc0002000ccc018cc008cc000600006000060,
  0x740085500020016840146b0144b000720003200007000060168400e0a000070000600152000720003200006016840015200007000060146b0015200032000060003000156000250e6090085512429,
  0x18cc008cc00a5000854016ea00006008cc0007400855000060146400c0a14469001520000700006008cc00855016ea0002001ccc008cc0002000ccc018cc008cc0085000032000060003000c6a00006,
  0x17440152a0150a016ea014ca016aa014aa0168a0148a00c0a0015200007000060085500e6a0e60800006008cc0002000ccc018cc008cc00074008550146a00006008cc0002001ccc008cc0002000ccc,
  0x1854008550146a00e6a0e608000060002000074008550146a0000600072000320000601744016ea016ca016aa0168a00e0a00c0a0015200007000060085500e6a0e6080000600072000320000600040,
  0x25016ca0088c0002000c8c0188c0088c0002000c8c0188c0088c008500000600131001310006c000000046c0106c0006c000000146c0046c0106c0006c004300142a0000600020000200006000060,
  0x104a14428104280005200006000010144a0104a14428104280005200006002500088c0002000c8c0188c0088c0002000c8c0188c0088c00a500089400855016ea016ca0088c0002000c8c0188c0088c,
  0x6000400002000c8c0188c0088c0002001c8c0088c0002000c8c0188c0088c0004000045000060004500006000250144a144280005200006000010144a0104a14428104280005200006000010144a,
  0x10ac000ac00000004ac010ac00000004ac010ac000ac00000014ac004ac010ac000ac006700088c016ca0002000c8c0188c0088c008500006c00120001200000600025000060006c000060012000120,
  0xac00045000ac00000004ac010ac000ac00000004ac010ac00000004ac010ac000ac00470000740085500006000ac000740085500006000740085500006000ac00006000ac00045000ac00000004ac,
  0x18cc008cc00006000530000600053000060005300006000530000600a50016c4014cb016aa0168a0142a0000700006000530000600053000060005300006000530000600250000ac000250000600006,
  0x4ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c00a500089400855016ea016ca0088c0002000c8c0188c0088c00060000400002000ccc,
  0xac00000014ac004ac010ac000ac006700004001744016ea016ca016aa0168a0142a0000700006000530000600053000060005300006000530000600250000ac000250000600006000ac00045000ac,
  0x510000600071000060007100006000ac016c4016aa0168a0000700006000ac000060002500006000ac00006000ac00045000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac,
  0x70000600290016840142a0000700006016840142a0000700006016840142a0000700006016840142a00e0a0000700006016840142a00c0a0000700006016840142a00a0a00007000060009000006,
  0x855016ea0007400855016ca0002001ccc00ccc018cc008cc00890016840142a0000700006016840142a0000700006016840142a00e0a0000700006016840142a00c0a0000700006016840142a00a0a,
  0x6000ec00000004ec010ec000ec00000004ec010ec00000004ec010ec000ec00690000cc00000004cc010cc000cc00000004cc010cc00000004cc010cc000cc004900002000ccc018cc008cc00074,
  0xcc00690016840000700006000cc0000100006000060126a00006000cc000800002000cec018ec008ec0000100006008ec00025008ec0002001cec00cec018ec008ec00a900000100006000ec00120,
  0x6000060126a00006000cc000800002000cec018ec008ec0000100006008ec00025008ec0002001cec00cec018ec008ec00a90000cc00000004cc010cc000cc00000004cc010cc00000004cc010cc,
  0x740085500e6a0e6080000600040000400004000040008540174a016ea016ca016aa0168a0142a0005200007000060005300006002500124a0104a104280000600080016840000700006000cc00001,
  0x400002000c8c0188c0088c0002500006000060088c0002000c8c0188c0088c0006000060000600006000074008550126a00e6a0e6080000600060000600007400855000b400075000d60126a00006,
  0xb600032000060023000030000000048c0108c0008c000000148c0048c0108c0008c006300006c000000046c0106c0006c000000146c0046c0106c0006c004300142a0122a0102a000060002000020,
  0x2000ccc018cc008cc0007400855016ca016a40168a0000700006008cc0002000ccc018cc008cc0085001744016ea016ca016aa0168a14429000070000600156016a40168a0142a0a6090000700006,
  0x7300006006700027000000004ec010ec000ec00000004ec010ec000ec0047000006000740085500c6a0c60800006000710000600071008cc0002000ccc018cc008cc00a5000854016ea016ca008cc,
  0x70000600290016840142a00c0a0000700006016840142a00c0a0000700006016840142a00e0a00c0a0000700006016840142a00c0a000070000600002000060009000006000510010c0007200006,
  0x168400c0a00007000060012c000250012c000000052c0112c006900168400c0a00007000060012c000250012c000000052c0112c0012c00490016840142a00c0a0000700006016840142a00e0a00c0a,
  0x700006016a40142a00c0a0000700006000020000600090000060025000006000800002001d2c00d2c0192c0092c0007400855016ea000740085500006016840142a00c0a000b2000070000600890,
  0x142a00c0a00007000060054c006900005300007000060014c00001000060014c000000154c0054c0014c00490016a40142a00c0a0000700006016a40142a00c0a0000700006016a40142a00e0a00c0a,
  0x53000060005300006000800002001d4c00d4c0194c0094c0007400855016ea000740085500006016840142a00c0a0080a000b20000700006008900005300007000060014c00001000060014c01684,
  0x470008cc0006000060000740085500c6a0c608000060006000060016a40168a000720000700006000600004000040000010124a0104a12428104280000600040016a40168a0142a00c0a0000700006,
  0x16ea016ca016aa0168a000070000600053000060005300006000530000600250000ec00045000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec,
  0x6000740085500e6a0e608000060007100a6a00006000710000600071000ec016c4016aa0168a0000700006000ec00045000ec00000004ec010ec000ec00000004ec010ec000ec006700004001744,
  0x700006016840142a00a0a0000700006016840142a00a0a0000700006016840142a00e0a00a0a0000700006016840142a00c0a00a0a0000700006016840142a00a0a0000700006000900000600051,
  0x110c000000050c0110c0010c00490016840142a00a0a0000700006016840142a00a0a0000700006016840142a00e0a00a0a0000700006016840142a00c0a00a0a000070000600290016840142a00a0a,
  0x1d0c0090c008900168400a0a00007000060010c000250010c000250010c000000050c0110c0010c006900168400a0a00007000060010c000250010c000250010c000000050c0110c0010c000000050c,
  0x142a0000700006016840142a00e0a0000700006016840142a00c0a0000700006016840142a0080a0000700006000b000006000800002000d0c0190c0090c0007400855016ea0007400855016ca00020,
  0x7000060010c00001000060010c000010124a12428000060010c000000050c0110c0010c000000050c0110c000000050c0110c0010c004b0016840142a0000700006016840142a000070000601684,
  0x2000d0c0190c008b0016840124a0104a00a0a124281042800007000060010c00001000060010c000010124a12428000060010c000000050c0110c0010c006b0016840124a0104a00a0a1242810428,
  0x90000060005100072000060027000006000740085500e6a0e6080000600060000400004000040000250124a0104a124281042800006000a00002000d0c0190c0007400855016ea0007400855016ca,
  0x6016840142a00e0a00c0a000070000600290016840142a00c0a0000700006016840142a00c0a0000700006016840142a00e0a00c0a00007000060000200006016840142a00c0a00a0a0000700006,
  0xb200007000060092c008900168400c0a00007000060012c000250012c000000052c0112c0012c006900168400c0a00007000060012c000250012c000000052c0112c00490016840142a00c0a00007,
  0xc0a00007000060000200006016c40142a00c0a00a0a000070000600090000060025000006000800002001d2c00d2c0192c0092c0007400855016ea016840142a000d20000700006016840142a00c0a,
  0x14c006900005300007000060014c00001000060014c016840142a00c0a00007000060054c00490016c4016aa0142a00c0a0000700006016c4016aa0142a00c0a0000700006016c4016aa0142a00e0a,
  0xd4c0194c0094c0007400855016ea016840142a0080a000d200007000060168400c8b0142a00c0a0080a000b200007000060094c008900005300007000060014c00001000060014c000000154c0054c,
  0x600250000060007400855000060005100072000060004000040000010124a0104a12428104280000600040016c4016aa0168a0142a00c0a000070000600053000060005300006000800002001d4c,
  0x1000060054c0014c004900000200006016c4016aa0142a00e0a0000700006016c4016aa0142a00e0a0000700006016c4016aa0142a00e0a0000700006016c40142a00e0a00a0a000070000600090,
  0x6000740085500006016840142a00e0a0080a000b200007000060094c008900005300007000060014c00001000060014c000000154c0054c0014c006900005300007000060014c00001000060014c,
  0x600060000600004000040000010124a0104a12428104280000600040008540174a016ea016ca016aa0168a0142a00e0a00007000060005300006000800002001d4c00d4c0194c0094c0007400855,
  0xc0a0000700006016840142a0080a0000700006000b000006000510000600060000650007200006000650007200006002700000600250000060005100006000740085500e6a0e608000060007100a6a,
  0x52c0112c0012c000000052c0112c000000152c0052c0112c0012c004b0016840142a0000700006016840142a0000700006016840142a0102a0000700006016840142a00e0a0000700006016840142a,
  0x7400855016ca0002000d2c0192c008b00005300007000060012c00001000060012c000250012c000000152c0052c0112c0012c006b00005300007000060012c00001000060012c000250012c00000,
  0x700006016c40168a0142a0080a0000700006000b00000600040008540174a016ea016ca016aa0168a0142a00a0a000070000600040000400005300006000a00002000d2c0192c0007400855016ea,
  0x50c0110c0010c000000050c0110c000000050c0110c0010c004b0016c40168a0142a0000700006016c40168a0142a0000700006016c40168a0142a00e0a0000700006016c40168a0142a00c0a,
  0x8b0016a40168a0124a0104a00a0a124281042800007000060010c00001000060010c000000050c0110c0010c006b0016a40168a0124a0104a00a0a124281042800007000060010c00001000060010c,
  0x18cc008cc000600006000060000740085500e6a0e60800006000600004000040000010124a0104a124281042800006000a00002000d0c0190c0007400855016ea0007400855016ca0002000d0c0190c,
  0x2000ccc018cc008cc0085001744016ea016ca016aa0168a14429000070000600156016a40168a0142a0a6090000700006000b600032000060023000020000400002000ccc018cc008cc0002000ccc,
  0x47000006000740085500c6a0c60800006000710000600071008cc0002000ccc018cc008cc00a5000854016ea016ca008cc0002000ccc018cc008cc0007400855016ca016a40168a0000700006008cc,
  0xc0a0000700006016840142a00c0a0000700006016840142a00e0a00c0a00007000060009000006000510010c00072000060007300006006700007000000004ec010ec000ec00000004ec010ec000ec,
  0xc0a00007000060012c000250012c000000052c0112c0012c00490016840142a00c0a0000700006016840142a00e0a00c0a0000700006016840142a00c0a0000700006000020000600290016840142a,
  0x6000800002001d2c00d2c0192c0092c0007400855016ea000740085500006016840142a00c0a000b20000700006008900168400c0a00007000060012c000250012c000000052c0112c0069001684,
  0x6900005300007000060014c00001000060014c000000154c0054c0014c00490016a40142a00c0a0000700006016a40142a00c0a0000700006016a40142a00e0a00c0a0000700006000900000600250,
  0x2001d4c00d4c0194c0094c0007400855016ea000740085500006016840142a00c0a0080a000b20000700006008900005300007000060014c00001000060014c016840142a00c0a00007000060054c,
  0xc608000060006000060016a40168a000720000700006000600004000040000010124a0104a12428104280000600040008540174a016ea0168a0142a00c0a00007000060005300006000530000600080,
  0x60005300006000530000600250000ec00045000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0006000060000740085500c6a,
  0x6000710000600071000ec016c4016aa0168a0000700006000ec00045000ec00000004ec010ec000ec00000004ec010ec000ec006700004001744016ea016ca0168a0000700006000530000600053,
  0x142a00a0a0000700006016840142a00a0a0000700006016840142a00e0a00a0a0000700006016840142a00c0a00a0a000070000600090000060005100006000740085500e6a0e608000060007100a6a,
  0xa0a0000700006016840142a00a0a0000700006016840142a00e0a00a0a0000700006016840142a00c0a00a0a0000700006016840142a00a0a000070000600290016840142a00a0a000070000601684,
  0x250010c000250010c000000050c0110c0010c006900168400a0a00007000060010c000250010c000250010c000000050c0110c0010c000000050c0110c000000050c0110c0010c00490016840142a,
  0x16840142a00c0a0000700006016840142a0080a0000700006002b000006000800002000d0c0190c0090c0007400855016ea0007400855016ca0002001d0c0090c008900168400a0a00007000060010c,
  0x60010c000010124a12428000060010c000000050c0110c0010c000000050c0110c000000050c0110c0010c004b0016840142a0000700006016840142a0000700006016840142a00e0a0000700006,
  0x16840124a0104a00a0a124281042800007000060010c00001000060010c000010124a12428000060010c000000050c0110c0010c006b0016840124a0104a00a0a124281042800007000060010c00001,
  0x60007000006000740085500e6a0e6080000600060000400004000040000250124a0104a124281042800006000a00002000d0c0190c0007400855016ea0007400855016ca0002000d0c0190c008b0,
  0xc0a00007000060000200006016840142a00c0a00a0a000070000600290016840142a00c0a0000700006016840142a00c0a0000700006016840142a00e0a00c0a000070000600090000060005100072,
  0x8900168400c0a00007000060012c000250012c000000052c0112c0012c006900168400c0a00007000060012c000250012c000000052c0112c00490016840142a00c0a0000700006016840142a00e0a,
  0x16c4016aa0142a00e0a00c0a000070000600090000060025000006000800002001d2c00d2c0192c0092c0007400855016ea016840142a000d20000700006016840142a00c0a000b200007000060092c,
  0x14c000000154c0054c0014c006900005300007000060014c00001000060014c016840142a00c0a00007000060054c00490016c4016aa0142a00c0a0000700006016c4016aa0142a00c0a0000700006,
  0x5300006000800002001d4c00d4c0194c0094c0007400855016ea016840142a0080a000d20000700006016840142a00c0a0080a000b200007000060094c008900005300007000060014c0000100006,
  0xe0a0000700006000900000600250000060007400855000060005100072000060004000040000010124a0104a12428104280000600040008540174a016ea0168a0142a00c0a00007000060005300006,
  0x14c00001000060014c000000154c0054c0014c006900005300007000060014c00001000060014c00001000060054c0014c004900000200006016c4016aa0142a00e0a0000700006016c4016aa0142a,
  0x142a00e0a000070000600053000060005300006000800002001d4c00d4c0194c0094c000740085500006000740085500006016840142a00e0a0080a000b200007000060094c00890000530000700006,
  0x80a0000700006002b00000600051000060005100006000740085500e6a0e608000060007100a6a0000600060000600004000040000010124a0104a12428104280000600040008540174a016ca0168a,
  0x10c000250010c000000050c0110c0010c000000050c0110c000000150c0050c0110c0010c004b0016840142a0000700006016840142a00e0a0000700006016840142a00c0a0000700006016840142a,
  0x6000a00002000d0c0190c0007400855016ea0007400855016ca0002000d0c0190c008b00168400a0a00007000060010c000250010c000000150c0050c0110c0010c006b00168400a0a0000700006,
  0x40000010124a0104a12428104280000600040008540174a016ea016ca0168a0142a00a0a0000700006000530000600060000650007200006000650007200006000650007200006000700000600250,
  0x50c0110c000000050c0110c0010c004b0016c40168a0142a0000700006016c40168a0142a00e0a0000700006016c40168a0142a00c0a0000700006016c40168a0142a0080a0000700006002b000006,
  0xa0a124281042800007000060010c00001000060010c000000050c0110c0010c006b0016a40168a0124a0104a00a0a124281042800007000060010c00001000060010c000000050c0110c0010c00000,
  0x740085500e6a0e60800006000600004000040000010124a0104a124281042800006000a00002000d0c0190c0007400855016ea0007400855016ca0002000d0c0190c008b0016a40168a0124a0104a,
  0x7000060174a0007200006008540174a016ea016ca00a0a0080a00007000060174a016ca0007200070000720003200006000400002000ccc018cc008cc0002000ccc018cc008cc000600006000060,
  0xc0a00a0a000070000600854016ea016ca0168a0142a00a0a0000700006016ca0007200006008540174a016ea016ca0168a00a0a00007000060174a016ca00072008540174a016ea0168a00c0a00a0a,
  0x20000200002000020000600085405c2c016ea016aa0168a0142a
]
private def s4 : State := State.mk 4 1306684288976443342801920574846267016892666 11233403075637713037254764539998420871458565 3249225589806075950067 12635148 42952371638 58902408630 2363489084444036304931 292733975779082268 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5)]
private def w4 : List Nat := [
  0x48c0108c0008c006300006c000000046c0106c0006c000000146c0046c0106c0006c004300142a0122a000060001800a2a0a20800006000310082a0820800006000310084c00006001710084c00006,
  0xccc018cc008cc0085000006000250000605cac0170a016ea016ca016aa0168a000070000600176016a40168a0a6090000700006000b600032000060023000030000000048c0108c0008c000000148c,
  0xec0067000025000ec00025000ec00045000ec00000004ec010ec000ec00000004ec010ec00000004ec010ec000ec00000004ec010ec000ec00470008cc016ca016a40168a0000700006008cc00020,
  0xccc018cc008cc00a50008d400855016ea016ca008cc0002000ccc018cc008cc0006000074008550170a000ec00025000ec00025000ec00074008550170a00000004ec010ec000ec00000004ec010ec,
  0x45000ec00040016a40168a0000700006000530000600045000060005300006000530000600250000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc00020,
  0x72000060027000006000740085500c6a0c608000060007100006000710170a000ec00045000ec00045000ec00045000ec0170a00000004ec010ec000ec00000004ec010ec000ec0067000045000ec,
  0xc0a000070000600290016840142a00c0a00007000060168400c0a0000700006016840102a00c0a00007000060168400e0a00c0a00007000060168400c0a00007000060000200006000900000600051,
  0x250012c000250012c000650012c000000052c0112c00690000250012c000250012c000650012c000000052c0112c0012c004900168400c0a0000700006016840102a00c0a00007000060168400e0a,
  0xe0a00c0a0000700006016a400c0a0000700006000020000600090000060025000006000800002001d2c00d2c0192c0092c0007400855016ea0007400855000060168400c0a000b2000070000600890,
  0x60054c0069000001000060014c00001000060014c00053000060014c000000154c0054c0014c00490016a40142a00c0a0000700006016a400c0a0000700006016a40102a00c0a0000700006016a4,
  0x6000800002001d4c00d4c0194c0094c0007400855016ea0007400855000060168400c0a0080a000b200007000060089000001000060014c00001000060014c00053000060014c0168400c0a00007,
  0x600006000060000740085500c6a0c60800006000600006000060000400004000040000010144a0124a14428124280000600040016a40168a00c0a0017200007000060005300006000530000600053,
  0x168a0000700006000530000600045000060005300006000530000600250000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc00060,
  0x60007100006000710170a000ec00045000ec00045000ec00045000ec0170a00000004ec010ec000ec00000004ec010ec000ec0067000045000ec00045000ec00040008540170a016ea016ca016aa,
  0x7400855000060004000040000250144a0124a144281242800006000400168400a0a0017200007000060005300006000530000600250000060168400007000060005100006000d1000060005100a6a,
  0x50c0110c0010c004b0016840142a0000700006016840000700006016840102a00007000060168400e0a00007000060168400c0a0000700006016840080a0000700006000b000006000c0000c0,
  0x12428000060010c000000050c0110c0010c006b0000010124a12428000060010c000010144a14428000060010c000010144a0124a1442812428000060010c000000050c0110c0010c000000050c0110c,
  0x124a144281242800006000a00002000d0c0190c0007400855016ea0007400855016ca0002000d0c0190c008b0000010124a12428000060010c000010144a14428000060010c000010144a0124a14428,
  0xc0a00007000060168400e0a00c0a000070000600002000060168400c0a00a0a000070000600090000060005100072000060027000006000740085500e6a0e60800006000400004000040000250144a,
  0x650012c000000052c0112c004900168400c0a0000700006016840102a00c0a00007000060168400e0a00c0a000070000600290016840142a00c0a00007000060168400c0a0000700006016840102a,
  0xd2c0192c0092c0007400855016ea01684000d200007000060168400c0a000b200007000060092c00890000250012c000250012c000650012c000000052c0112c0012c00690000250012c000250012c,
  0x6016c4016aa00c0a0000700006016c4016aa0102a00c0a0000700006016c4016aa00e0a00c0a00007000060000200006016c400c0a00a0a000070000600090000060025000006000800002001d2c,
  0x14c00001000060014c00053000060014c000000154c0054c0014c0069000001000060014c00001000060014c00053000060014c0168400c0a00007000060054c00490016c4016aa0142a00c0a00007,
  0x6000530000600053000060005300006000800002001d4c00d4c0194c0094c0007400855016ea016840080a000d200007000060168400c8b00c0a0080a000b200007000060094c008900000100006,
  0x16c4010ca00e0a00a0a000070000600090000060025000006000740085500006000510007200006000400004000040000010144a0124a14428124280000600040016c4016aa0168a00c0a0017200007,
  0x490016c4010ca016aa0142a00e0a0000700006016c4010ca016aa00e0a0000700006016c4016aa0102a00e0a0000700006016c4010ca016aa00e0a0000700006016c4010ca016aa00e0a0000700006,
  0xb200007000060094c0089000001000060014c00001000060014c00053000060014c000000154c0054c0014c0069000001000060014c00001000060014c00053000060014c00001000060054c0014c,
  0x124280000600040008540170a016ea016ca016aa0168a00e0a00172000070000600053000060005300006000800002001d4c00d4c0194c0094c0007400855000060007400855000060168400e0a0080a,
  0x168400c0a0000700006016840080a0000700006000b00000600051000060005100006000740085500e6a0e608000060007100a6a00006000600006000060000400004000040000010144a0124a14428,
  0x250010c000650010c000000050c0110c0010c000000050c0110c000000150c0050c0110c0010c004b0016840142a0000700006016840000700006016840102a00007000060168400e0a0000700006,
  0x53000060025000006000a00002000d0c0190c0007400855016ea0007400855016ca0002000d0c0190c008b0000250010c000250010c000650010c000000150c0050c0110c0010c006b0000250010c,
  0x168a00c0a0000700006016c40168a0080a0000700006000b0000060004000040000010144a0124a14428124280000600040008540170a016ea016ca016aa0168a00a0a0017200007000060005300006,
  0x50c0110c0010c000000050c0110c000000050c0110c0010c004b0016c40168a0142a0000700006016c40168a0000700006016c40168a0102a0000700006016c40168a00e0a0000700006016c4,
  0x8b000001000060010c00001000060010c000010144a0124a1442812428000060010c000000050c0110c0010c006b000001000060010c00001000060010c000010144a0124a1442812428000060010c,
  0x600006000060000740085500e6a0e608000060006000060000400004000040000010144a0124a144281242800006000a00002000d0c0190c0007400855016ea0007400855016ca0002000d0c0190c,
  0x170a016ea016ca016aa0168a000070000600176016a40168a0a6090000700006000b600032000060023000020000400002000ccc018cc008cc0002000ccc018cc008cc0002000ccc018cc008cc00060,
  0x4ec010ec000ec00000004ec010ec00000004ec010ec000ec00000004ec010ec000ec00470008cc016ca016a40168a0000700006008cc0002000ccc018cc008cc0085000006000250000605c8c,
  0x8cc0002000ccc018cc008cc0006000074008550170a000ec00025000ec00025000ec00074008550170a00000004ec010ec000ec00000004ec010ec000ec0067000025000ec00025000ec00045000ec,
  0x600045000060005300006000530000600250000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc00a50008d400855016ea016ca,
  0x710170a000ec00045000ec00045000ec00045000ec0170a00000004ec010ec000ec00000004ec010ec000ec0067000045000ec00045000ec00040008540170a016ea016ca0168a000070000600053,
  0x142a00c0a00007000060168400c0a0000700006016840102a00c0a00007000060168400e0a00c0a000070000600090000060005100072000060007000006000740085500c6a0c608000060007100006,
  0x12c000250012c000650012c000000052c0112c0012c004900168400c0a0000700006016840102a00c0a00007000060168400e0a00c0a00007000060168400c0a000070000600002000060029001684,
  0x60025000006000800002001d2c00d2c0192c0092c0007400855016ea0007400855000060168400c0a000b2000070000600890000250012c000250012c000650012c000000052c0112c0069000025,
  0x14c00001000060014c00053000060014c000000154c0054c0014c00490016a40142a00c0a0000700006016a400c0a0000700006016a40102a00c0a0000700006016a400e0a00c0a000070000600090,
  0x194c0094c0007400855016ea0007400855000060168400c0a0080a000b200007000060089000001000060014c00001000060014c00053000060014c0168400c0a00007000060054c006900000100006,
  0x6000600006000060000400004000040000010144a0124a14428124280000600040008540170a016ea0168a00c0a001720000700006000530000600053000060005300006000800002001d4c00d4c,
  0x5300006000530000600250000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc00060000600006000060000740085500c6a0c608,
  0x45000ec00045000ec0170a00000004ec010ec000ec00000004ec010ec000ec0067000045000ec00045000ec00040008540170a016ea016ca0168a0000700006000530000600045000060005300006,
  0x400168400a0a0017200007000060005300006000530000601684000070000600250000060168400007000060005100006000d1000060005100a6a000060007100006000710170a000ec00045000ec,
  0x6016840102a00007000060168400e0a00007000060168400c0a0000700006016840080a0000700006002b000006000c0000c00007400855000060004000040000250144a0124a144281242800006,
  0x6b0000010124a12428000060010c000010144a14428000060010c000010144a0124a1442812428000060010c000000050c0110c0010c000000050c0110c000000050c0110c0010c004b00168400007,
  0x190c0007400855016ea0007400855016ca0002000d0c0190c008b0000010124a12428000060010c000010144a14428000060010c000010144a0124a1442812428000060010c000000050c0110c0010c,
  0xc0a00007000060168400e0a00c0a000070000600090000060005100072000060007000006000740085500e6a0e60800006000400004000040000250144a0124a144281242800006000a00002000d0c,
  0xc0a0000700006016840102a00c0a00007000060168400e0a00c0a000070000600002000060168400c0a00a0a000070000600290016840142a00c0a00007000060168400c0a0000700006016840102a,
  0xd200007000060168400c0a000b200007000060092c00890000250012c000250012c000650012c000000052c0112c0012c00690000250012c000250012c000650012c000000052c0112c0049001684,
  0x6016c4016aa00c0a0000700006016c4016aa0102a00c0a0000700006016c4016aa00e0a00c0a000070000600090000060025000006000800002001d2c00d2c0192c0092c0007400855016ea01684,
  0x14c00001000060014c00053000060014c000000154c0054c0014c0069000001000060014c00001000060014c00053000060014c0168400c0a00007000060054c00490016c4016aa0142a00c0a00007,
  0x700006000530000600053000060005300006000800002001d4c00d4c0194c0094c0007400855016ea016840080a000d200007000060168400c0a0080a000b200007000060094c008900000100006,
  0x16c4010ca016aa00e0a000070000600090000060025000006000740085500006000510007200006000400004000040000010144a0124a14428124280000600040008540170a016ea0168a00c0a00172,
  0x60014c00001000060014c00053000060014c00001000060054c0014c00490016c4010ca016aa0142a00e0a0000700006016c4010ca016aa00e0a0000700006016c4016aa0102a00e0a0000700006,
  0xd4c0194c0094c0007400855000060007400855000060168400e0a0080a000b200007000060094c0089000001000060014c00001000060014c00053000060014c000000154c0054c0014c0069000001,
  0xa6a00006000600006000060000400004000040000010144a0124a14428124280000600040008540170a016ca0168a00e0a001720000700006000530000600053000060005300006000800002001d4c,
  0x4b0016840000700006016840102a00007000060168400e0a00007000060168400c0a0000700006016840080a0000700006002b00000600051000060005100006000740085500e6a0e6080000600071,
  0x190c008b0000250010c000250010c000650010c000000150c0050c0110c0010c006b0000250010c000250010c000650010c000000050c0110c0010c000000050c0110c000000150c0050c0110c0010c,
  0x700006000530000600053000060006000065000720000600065000720000600065000720000600070000060025000006000a00002000d0c0190c0007400855016ea0007400855016ca0002000d0c,
  0x168a00e0a0000700006016c40168a00c0a0000700006016c40168a0080a0000700006002b0000060004000040000010144a0124a14428124280000600040008540170a016ea016ca0168a00a0a00172,
  0x1000060010c000010144a0124a1442812428000060010c000000050c0110c0010c000000050c0110c000000050c0110c0010c004b0016c40168a0000700006016c40168a0102a0000700006016c4,
  0x190c0007400855016ea0007400855016ca0002000d0c0190c008b000001000060010c00001000060010c000010144a0124a1442812428000060010c000000050c0110c0010c006b000001000060010c,
  0x8cc0002000ccc018cc008cc0002000ccc018cc008cc00060000600006000060000740085500e6a0e608000060006000060000400004000040000010144a0124a144281242800006000a00002000d0c,
  0x700006016ca00072008540170a016ea0168a00c0a00a0a00007000060007200006008540170a016ea016ca00a0a0080a0000700006016ca0007200070000720003200006000400002000ccc018cc,
  0x168a00c0a00a0a0000700006008540170a016ea016ca0168a0142a00a0a0000700006016ca00072008540170a016ea016ca0168a00a0a0000700006016ca0007200854016ea016ca0168a0102a00a0a,
  0x2000020000180082a0820800006000310084c00006000200002000020000200002000020000200002000060008540170a016ea016aa
]
private def s5 : State := State.mk 4 4791176391023070763872769238636834834174202 11930301363091834624509012868187478940495621 3249811057757902550003 12635148 43103370678 58902404534 2363489084444037353763 292733975779082268 5445847098730800331286897526106027494404 83441912337585486388456585334620928 9663677003 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 3, 2)]
private def w5 : List Nat := [
  0x146c0046c0106c0006c
]
private def s6 : State := State.mk 4 4791176391023070763872769238636834834174202 11930301363091834624509015174030488154320645 3249811057757902550003 12635148 43103370678 58902404534 2363489084448331272483 292733975779082268 5445847098730800331289203368977802333188 83441912337585486388456585334620928 9663709259 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 5, 2)]
private def w6 : List Nat := [
  0x46c0106c0006c
]
private def s7 : State := State.mk 4 4791176391023070763872769238636834834174202 11930301363091834663194639095855612531617541 3249811057757902550003 12635148 43103370678 58902404534 2363489102036222349603 292733975779082268 5445847098730839016913125194102179630084 83441912337585486388456585334620928 9665773643 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 7, 2)]
private def w7 : List Nat := [
  0x46c0106c0006c
]
private def s8 : State := State.mk 4 4791176391023070802558397773273877814399226 11930301363092309993493543187178783790903045 3249812183674989261811 12635148 43170516406 58902371766 2363490210343943147811 292733975779082268 5445847098889256656315426201155677457412 83441912337585486388456585334620928 9680453707 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 8, 2)]
private def w8 : List Nat := [
  0x14ac004ac010ac000ac00630016ca000060088c0168a000250088c0002000c8c0188c0088c0006500006016ca0168a0088c008500000600111001110000600051000060003100e2a0e20800006,
  0x4ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec006700003200006000300023000894008550108a000ac00025000ac00000004ac010ac000ac,
  0xc0a000070000600090000ec0000100006000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec0047000025000ec00000,
  0x16840108a00c0a00a0a000070000600290016840108a00c0a0000700006016840108a0122a00c0a0000700006016840108a00e0a00c0a0000700006016840108a00c0a00a0a0000700006016840108a,
  0x10c000000050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c00490016840108a0122a00c0a0000700006016840108a00e0a00c0a0000700006016840108a00c0a0000700006,
  0xa500002500006000250000600025000060002500006002500090c0089001854008550172a000000050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c00690000250010c00025,
  0x80000250090c000250090c0007300007000060090c0004000001000060092c000060002000d2c0192c0092c000060002001d2c0092c000060002000d2c0192c0092c0000600001000060092c00006,
  0x6c00006000cc00025000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc006700002001084000320000700006000330000600060,
  0x6000cc00006000cc00025000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0047000894008550108a000cc0000100006000cc,
  0xc0a0000700006016840108a0122a00c0a0000700006016840108a00e0a00c0a0000700006016840108a00c0a0000700006016840108a00c0a00a0a000070000600090000320000600030000cc00001,
  0x150c0050c0110c0010c00490016840108a0122a00c0a0000700006016840108a00e0a00c0a0000700006016840108a00c0a00a0a0000700006016840108a00c0a000070000600290016840108a,
  0x2500090c0089001854008550172a000000050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c00690000250010c000250010c000000050c0110c0010c000000050c0110c0010c,
  0x60090c0004000001000060092c000060002000d2c0192c0092c000060002001d2c0092c000060002000d2c0192c0092c0000600001000060092c0000600a50000250000600025000060002500006,
  0x6016c4016aa0168a0108a0000700006000900088c00a500002001084000070000600060000200108400c0a0017200072000320000700006000330000600080000730090c000250090c0007300007,
  0x290016c4016aa0168a0108a0000700006016c4016aa0168a0108a0000700006016c4016aa0168a0108a00e0a0000700006016c4016aa0168a0108a00c0a0000700006016c40168a0108a00a0a00007,
  0x16c4016aa0168a0108a0000700006016c4016aa0168a0108a00e0a0000700006016c4016aa0168a0108a00c0a0000700006016c40168a0108a00a0a0000700006016c4016aa0168a0108a0000700006,
  0x14ac004ac010ac000ac00690000010124a1242800006000ac000250144a00006000ac00000004ac010ac000ac00000004ac010ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00490,
  0x16ca0168a008ac00025000060168a0146a00006008ac00890000010124a1242800006000ac000250144a00006000ac00000004ac010ac000ac00000004ac010ac00000014ac004ac010ac000ac00000,
  0x88c00850000060006c0000600040000250088c0002000c8c0188c0088c0002001c8c0088c0002000c8c0188c0088c000800000100006008ac00001000060168a0146a0000600cac008ac0006500006,
  0x4ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00670016ca0088c000250088c0002000c8c0188c0088c00854124290085500006016ca,
  0x250000600250000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac004700089400855000060170a000ac0000100006000ac00025000ac,
  0x600004000001008cc000060002000ccc018cc008cc000060002001ccc008cc000060002000ccc018cc008cc00006008940085500006016ca008cc0000600a50000250000600025000060002500006,
  0xac00000014ac004ac010ac000ac0067000025000ac0000100006000ac000010144a00006000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac004700088c00a50,
  0x88c0002001c8c0088c0002000c8c0188c0088c0006000025000060170a000ac0000100006000ac000010144a00006000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac,
  0x670016ca000060088c0168a00001000060088c0002000c8c0188c0088c0000100006000750006c016ca0168a0146a000060088c008500000600100001000000600040000250088c0002000c8c0188c,
  0x146a00006008940106c00075008550108a01854008550146a0000601854008550146a0000600000014ac004ac010ac000ac0146a0000600000014ac004ac010ac000ac00000014ac004ac010ac000ac,
  0x146a0000601854008550146a0000600000014ac004ac010ac000ac0146a0000600000014ac004ac010ac000ac00470008940106c00075008550108a000ac01854008550000600894000750006c00855,
  0x16840108a00e0a0000700006016840108a00c0a0000700006016840108a00a0a0000700006016840108a000070000600090000ac01854008550000600894000750006c008550146a000060185400855,
  0x122a0000700006016840108a00e0a0000700006016840108a00c0a0000700006016840108a00a0a0000700006016840108a000070000600290016840108a0000700006016840108a0122a0000700006,
  0x6008cc000250146a00006008cc0089000025000cc00001000060006c00006000cc008550172a00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00690016840108a,
  0x750006c008550146a00006008cc01854008550146a00006008cc01854008550146a00006008cc000250146a00006008cc00a900000100006008cc01854008550146a00006008cc01854008550146a,
  0x700006000900146a00c6a0c6080000600025000060088c0006c00006000710108a0088c0002000c8c0188c0088c00001000060006c0146a000060088c00a5000060000800000100006008cc00894,
  0x108400c0a00007000060108400a0a000070000601084000070000600290010840146a00007000060108400007000060108400e0a00007000060108400c0a00007000060108400a0a000070000601084,
  0xac0069000001000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac004900108400007000060108400e0a0000700006,
  0xcac008ac0002001cac008ac018940106c000750168a008ac0089000001000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac,
  0x144a0124a12428000060002000c8c0188c0088c008500000600100001000000600100000060004000001000060088c0002000c8c0188c0088c000600006000060000800002001cac008ac0002001cac,
  0xac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00670016ca0088c000250088c0124a12428000060002000c8c0188c0088c,
  0xac00000014ac004ac010ac000ac004700089400855000060170a000ac000010124a1242800006000ac000250144a00006000ac00894008550146b00006000ac0106c000750170a00000004ac010ac,
  0x60000100006000cc00000014cc004cc010cc000cc00630000ac000010124a1242800006000ac000250144a00006000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac,
  0x10c00490000250002500025000250000600025002900144a0000601854008550124a1242800006000510011100006000510000600032000060003000230008540172a0170a016ca016aa0168a00007,
  0x150c0050c0110c0010c000000150c0050c0110c0010c000000050c0110c0010c00690000000150c0010c000250010c000000150c0050c0110c0010c000000150c0050c0110c0010c000000050c0110c,
  0xd0c0090c0000600a900008000080000800008000080000800000600090000010090c0002500d0c0090c0168400007000060090c0002500d0c0090c0089001854008550172a00894008550170a00000,
  0x6001000000600894000750006c0085500006000450000600080000010090c000060008000d0c0090c000060002001d0c0090c000060008000d0c0090c000060007300007000060090c0000600080,
  0x1242800006000510011100006000510000600032000060003000020008540172a0170a016ca016aa0168a0017200032000070000600033000060004000025008550144a0124a12428000060010000100,
  0x150c0010c000250010c000000150c0050c0110c0010c000000150c0050c0110c0010c000000050c0110c0010c0049000025000250002500025000250000600025000900144a0000601854008550124a,
  0xd0c0090c0168400007000060090c0002500d0c0090c0089001854008550172a00894008550170a000000150c0050c0110c0010c000000150c0050c0110c0010c000000050c0110c0010c0069000000,
  0x8000d0c0090c000060002001d0c0090c000060008000d0c0090c000060007300007000060090c000060008000d0c0090c0000600a9000080000800008000080000800000600290000010090c00025,
  0x168a00c0a001720007200032000070000600033000060004000025008550144a0124a1242800006001000010000006001000000600894000750006c0085500006000450000600080000010090c00006,
  0x6001110088c0002000c8c0188c0088c0144a0124a12428000060002000c8c0188c0088c00a500006000020008540172a0170a016ca016aa0168a00172000070000600020008540172a0170a016aa,
  0x60108400a0a0000700006010840000700006002900108400007000060108400007000060108400e0a00007000060108400c0a00007000060108400a0a0000700006010840000700006000900108a,
  0x144a00006000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac004900108400007000060108400e0a00007000060108400c0a00007,
  0x1242800006000ac000250144a00006000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00690000250124a1242800006000ac00025,
  0x6008ac018940106c000750168a0146a00c6a0c6080000600cac008ac018940106c00075016ca0168a0146a00006008ac018940106c000750168a0146a00c6a0c60800006008ac00890000250124a,
  0x8c004700144a0124a124280000600040000250088c0124a12428000060002000c8c0188c0088c0144a00006001000010000006001000000600025000060088c0006c00006000800000100c6a0c608,
  0x8ac00025008ac0002000cac018ac008ac00a500008c000000148c0008c000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c,
  0x250000600006000520000600250000060185400855000060168a000060011100111016ca008ac000250085500006016ca008ac016ca0002000cac018ac008ac00850000940007500855000060170a,
  0x48c0108c0008c0067000040001000010000006001000000600025000060000600001000060000600855000060168a00006001000010000006000250000600006000400002500052000060005300006,
  0x10ca010aa0168a0080a0011200007000060002500025000250004500090000000148c0048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c,
  0x10ac000ac0049000025008540172a0170a0150a010ea016ca010ca010aa0168a0080a00112000070000600025000250002500045002900002500025010740184c008550442c0172a0170a010ea016ca,
  0xac00000014ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac0069000000014ac000ac00000014ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000004ac,
  0x6008ac00006000800000600cac008ac0000600a9000025008ac000010000600cac008ac01074000750184c008550170a016ca008ac000010000600cac008ac0089000000014ac000ac00000014ac,
  0x600009400855000060170a0008c000000148c0008c000000148c0008c000800000100006008ac00006000800000600cac008ac000060002500006008ac00006000800000600cac008ac0000600001,
  0x10ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac006700088c0002000c8c0188c0088c00a50001110142a000060004000040,
  0x4ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0047000025000060170a000ac000010124a00006000ac000010144a1442800006000ac00000004ac,
  0x6000530000600850008540172a0170a016ca016aa0168a0000700006000530000600025000060005300006000530000600250000ac000010124a00006000ac000010144a1442800006000ac00000,
  0x25000006016ca0088c0002000c8c0188c0088c008500002000c8c0188c0088c000250088c0002001c8c0088c0002000c8c0188c0088c00060000400002500006016ca008cc00006000530000600053,
  0x14ac004ac010ac000ac00670016ca0088c0002000c8c0188c0088c0002000c8c0188c0088c00040016c4010cb016aa0168a00c8b00007000060005300006000250000600053000060005300006,
  0x14ac004ac010ac000ac004700002500855000060170a000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac,
  0x108a00a0a0000700006016840108a000070000600090000060168a00006001110000600051000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac,
  0x700006016840108a00a0a0000700006016840108a000070000600290016840108a0142a0000700006016840108a0000700006016840108a00e0a0000700006016840108a00c0a000070000601684,
  0xcc0069000025000cc00025000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00490016840108a0000700006016840108a00e0a0000700006016840108a00c0a,
  0x8cc00025008cc00040000250000600025000060002500006000250000600250008cc0089000025000cc01854008550172a00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc,
  0x5200006000ec00000014ec004ec000ec00000014ec004ec000ec00000014ec004ec000ec004b0000060025000006000510000600100001000000600025000060006c000060008000025008cc00025,
  0x8ec008b00000100006000ec0000100006000ec0172a0000100855000060170a00000014ec004ec000ec00000014ec004ec000ec00000014ec004ec000ec006b00000100006000ec000010144a14428,
  0xcec008ec0000600ab0000a0000a0000a0000a0000a0000a0000a0000b000006000010000600cec008ec0168400e8b000070000600cec008ec0002500006016ca008ec016840108b000070000600cec,
  0x250002500025000900172a0124a00052000060005100006000a0000a000cec008ec0000600025008ec000060002001cec008ec00006000a000cec008ec000060002500006016ca008ec00006000a0,
  0x14ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec004900002500025000250002500025002900002500025016840080a00112000070000600025,
  0x855000060168a00cec008ec0089000001000ec00000014ec000ec0168400112000070000600000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec0069000001000ec,
  0x8ec000060002001cec008ec000060008000cec008ec00006018540085500006016ca008ec0000600a900000100cec008ec0185400855000060168a00cec008ec018540085500006016ca008ec01854,
  0x600004000040000250172a0144a0124a144280000600040000250172a0144a0124a144280000600040000250144a144280005200006000250144a144280005200006000800185400855000060172a,
  0x16ca016aa0168a0108a00e0a000070000601704016ca016aa0168a0108a00c0a000070000601704016ca0168a0108a00a0a000070000601704016ca016aa0168a0108a0000700006000900000600040,
  0x601704016ca0168a0108a00a0a000070000601704016ca016aa0168a0108a00007000060029001704016ca016aa0168a0108a0142a000070000601704016ca016aa0168a0108a000070000601704,
  0x48c0108c0008c000000148c0048c0108c0008c0049001704016ca016aa0168a0108a000070000601704016ca016aa0168a0108a00e0a000070000601704016ca016aa0168a0108a00c0a00007,
  0x250008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00690000250008c000250008c000000048c0108c0008c000000048c0108c0008c,
  0x2001cac00cac018ac008ac0002001cac008ac0002000cac018ac00a500108400007000060002500025000250002501084000070000600250000060168a00c6a0c608000060088c00890000250008c,
  0xc6a0c6080000600c8c0088c00025000060168a00c6a0c6080000600c8c0088c0002500006016ca0168a000060088c000400002001cac00cac018ac008ac0002001cac008ac01854008550108a008ac,
  0x1000010000006001000000600025000060006c000060008000025000060168a
]
private def s9 : State := State.mk 4 4791176391023070763872771545605744223277306 11930301363092309993484098454213044500213509 3249812183674989261811 12635148 43170516406 58902371766 2363490210343943147811 292733975779082268 5445847098889256656315426201155677457412 83441912337585486388456585334620928 9680453707 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 8, 2)]
private def w9 : List Nat := [
  0xac0146a0000600000014ac004ac010ac000ac0146a0000600000014ac004ac010ac000ac004700188c0088c0002000c8c0188c0088c00a50000060011100111000060005100c2a0c2080000600031,
  0x14ac004ac010ac000ac00000014ac004ac010ac000ac0067000045000060168a000ac000c000006000ac0088c00006000c000006000ac0146a0000600000004ac010ac000ac00000004ac010ac,
  0x855000060168a0108a000ac000c000006000ac0088c00006000c000006000ac0146a0000600000004ac010ac000ac00000004ac010ac000ac0146a0000600000014ac004ac010ac000ac0146a00006,
  0x10ac000ac0146a0000600000014ac004ac010ac000ac004700188c0088c0002000c8c0188c0088c00850000250188c0088c0000100006000060088c000060188c0088c0002001c8c0088c0006000025,
  0x14ac004ac010ac000ac0067000045000060168a000ac000c000006000ac0088c00006000c000006000ac0146a0000600000004ac010ac000ac00000004ac010ac000ac0146a0000600000014ac004ac,
  0x6000ac0088c00006000c000006000ac0146a0000600000004ac010ac000ac00000004ac010ac000ac0146a0000600000014ac004ac010ac000ac0146a0000600000014ac004ac010ac000ac00000,
  0x52000060010000854000060006c00855000060185400855000060011100052000060025000006000510000600051000060168a000250188c0088c000600002500855000060168a0108a000ac000c0,
  0x10cc000cc0047001854008550108a000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc006700146a00e6a0e608000060012000006008550000600071,
  0x60000100006016840108a0126a0000700006002900000100006000010000600001000060000100006016840108a0126a000070000600090000cc00000014cc004cc010cc000cc00000014cc004cc,
  0x1000ec01854008550000600000014ec004ec010ec000ec00000014ec004ec010ec000ec0069000001000ec00001000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec0049000001,
  0x14ac004ac010ac000ac00000014ac004ac010ac000ac006700144a0000601854008550172a0124a0000600040000600006000060000800002001cec008ec0002001cec008ec00025008ec00890,
  0x4ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0047000025008550108a000ac00000014ac000ac00045000ac00000004ac010ac000ac00000014ac004ac010ac000ac,
  0x6002b0010840144a0000700006010840000700006010840106a00007000060108400007000060108400c0a00007000060000200006000b00000600071000ac00000014ac000ac00045000ac00000,
  0x8550108a00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc006b0010840000700006010840106a00007000060108400007000060108400c0a000070000600002,
  0x18cc008cc0002000ccc018cc00ab00000100006008cc00006018cc008cc0000100006018cc008cc0002000ccc018cc008cc0002000ccc018cc008b000000014cc000cc01854008550172a0000100006,
  0x124a000060005100006000600006000060000250146a00e6a146480e60800006000a00000100006008cc00006018cc008cc00120018cc008cc0002001ccc008cc0000100006018cc008cc0002000ccc,
  0x45000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac006700144a0000601854008550172a,
  0x14ac000ac00045000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0047000025008550108a000ac00000014ac000ac,
  0x60108400c0a00007000060000200006002b0010840144a0000700006010840000700006010840106a00007000060108400007000060108400c0a00007000060000200006000b00000600071000ac,
  0xcc01854008550172a0000100006008550108a00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc006b0010840000700006010840106a00007000060108400007,
  0x1ccc008cc00025018cc008cc0002000ccc018cc008cc0002000ccc018cc00ab00000100006008cc00006018cc008cc00025018cc008cc0002000ccc018cc008cc0002000ccc018cc008b000000014cc,
  0x6016840108a0000700006016840108a00c0a0000700006016840108a00a0a0000700006016840108a00007000060009000006000a00000100006008cc00006018cc008cc00120018cc008cc00020,
  0x690016840108a0000700006016840108a0000700006016840108a00c0a0000700006016840108a00a0a0000700006016840108a000070000600290016840108a0144a0000700006016840108a00007,
  0x10cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0049000000014cc000cc01854008550172a00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc,
  0x6008ec0000100006008ec0000100006008ec0002001cec008ec00a90008cc0089000000014cc000cc0004000045000520000600045000520000600045000520000600250000cc00000014cc004cc,
  0x6000400004001854008550172a0144a0124a00006000600006000060000250146a00e6a146480e60800006000800000100006008cc000010146a1464800006008cc0002001ccc008cc0008000001,
  0xac00670000250188c0088c000450188c0088c0002000c8c0188c0088c00850000250188c0088c000250188c0088c0002001c8c0088c000450188c0088c0002000c8c0188c0088c00a50000060006c,
  0x4ac010ac000ac004700002500855000060170a000ac016840000700006000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac,
  0x60000250146a00e6a0e60800006000250085500006016ca000060002500855000060168a0000600071000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac,
  0x6c008550000600071000060168a000c00088c0084c00e6a0e608000060188c0088c000c00006c0146a000060188c0088c0002000c8c0188c0088c0085000006001000010000006000400006000060,
  0x10ac000ac0047001854008550108a000ac01854008550108a00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac006700146a00e6a0e608000060002500006,
  0x8cc000060002001ccc018cc008cc000060002001ccc00ccc018cc008cc0000600a50000250000600025000060002500006000250000600250000ac00000014ac004ac010ac000ac00000014ac004ac,
  0x4700108a0088c000c00006c0146a000060188c0088c0002000c8c0188c0088c00a5000060000600006000060000400002001ccc018cc008cc000060002001ccc018cc008cc0000601854008550108a,
  0x600000004ac010ac000ac0088c0006c0146a0000600000004ac010ac000ac0006c0146a00e6a0e6080000600000014ac004ac010ac000ac0146a00e6a0e6080000600000014ac004ac010ac000ac,
  0xe6080000600000014ac004ac010ac000ac00000014ac004ac010ac000ac006700004500855000060168a000ac0000100006000ac0088c00e6a0e608000060012000006000ac0006c0146a00e6a0e608,
  0x60002500006000ac0088c0006c000060007100000004ac010ac000ac0088c0006c0146a0000600000004ac010ac000ac0006c0146a00e6a0e6080000600000014ac004ac010ac000ac0146a00e6a,
  0x70000601084000070000600290010840146a00007000060108400007000060108400e0a00007000060108400c0a00007000060108400a0a0000700006010840000700006000900146a00e6a0e608,
  0x69000001000cc00025000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc004900108400007000060108400e0a00007000060108400c0a00007000060108400a0a,
  0x2001ccc008cc0002001ccc008cc0002001ccc008cc018940106c000750168a008cc0089000001000cc00025000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc,
  0x188c0088c00120000060188c0088c000600004500855000060168a000ac0000100006000ac0088c0006c00e6a0e608000060012000006000ac0006c0146a00e6a0e6080000600060000600006000080,
  0x10ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac006700172a0002000c8c0188c0088c008500144a0124a00006001000010000006001000000600040000c000e6a0e60800006,
  0xac00000014ac004ac010ac000ac00470010b40088c0184c008550170a000ac00000014ac000ac00000014ac000ac010b40088c010750184c008550170a00000014ac004ac010ac000ac00000004ac,
  0x6016aa000060185400855000060168a00006001110011100006018540000600855000060168a000060007100000014ac000ac00000014ac000ac00000014ac004ac010ac000ac00000004ac010ac,
  0x6001000010000006000400002001ccc008cc00052000060002000ccc018cc008cc0005200006000530000600a5000025000520000600025000520000600053000060025000006000060185400855,
  0xc8c0188c0088c00a5000060000600006000060000250146a00e6a146480e608000060010000100000060010000006000b40088c010750184c00855016aa0000600025000060000600855000060168a,
  0x2500006014f4044ac0088c010750184c008550442c0172a010ea016ca010ca016aa010aa0168a0124a0080a0011200007000060002500025000450009000052000060005300006002500088c00020,
  0xcc00000014cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc004900002500006016840124a0080a0011200007000060002500025000450029000025,
  0x25008cc00025008cc0089000000014cc000cc00000014cc000cc00025000060088c0000600000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0069000000014cc,
  0x6000510142a000060001800040000400004000040000800000100006008cc0088c000060000100006008cc0088c000060000100006008cc0088c00006000800000600ccc008cc0088c0000600a90,
  0x88c0002000c8c0188c0088c0002001c8c0088c0004000025016ca00006008ac0168a00006000530000600850000450000600053000060004500006002500088c00a500000600051000060011100111,
  0x14cc004cc010cc000cc006700005200006002500000600051016ca000060088c0168a0002000c8c0188c0088c00040000450000600053000060004500006002500088c008500002000c8c0188c,
  0x6000cc0000100006000cc0006c00006000cc0000601854008550000600000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc,
  0x894008550150a00006000cc0000601854008550000600000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc004700108400007,
  0x14cc004cc010cc000cc0067000052000060006000100008940006c008550000600060000600000100e6a0e60800006018540085500006018540085500006000710000601854008550000600111000cc,
  0x8550108a000cc0000100006000cc00006000cc0000600025000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000,
  0x111000cc0000100006000cc00006000cc0000600025000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0047000894,
  0x600290016840108a0122a0000700006016840108a0122a0000700006016840108a0122a0000700006016840108a0122a00c0a00007000060000200006016840108a0122a00007000060009000006,
  0x14ec004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00490016840108a0122a0000700006016840108a0122a00c0a00007000060000200006016840108a0122a00007,
  0x60090c00a90008900000100006000ec01854008550000600000014ec004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec006900000100006000ec00025000ec00000,
  0x144280000601854008550124a124280000600040000600010000006008940085500006000800014000006008ec0000100006008ec0000100006008ec0008000001000060090c00001000060090c00001,
  0xac00000014ac000ac00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac006700144a,
  0x520000600250000ac00000014ac000ac00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0047000894008550108a,
  0x700006016840108a0142a0122a0000700006016840108a0142a00e0a0000700006016840108a0142a00c0a0000700006016840108a0142a00a0a0000700006016840108a0142a000070000600090,
  0x14ec004ec010ec000ec00490016840108a0142a0122a0000700006016840108a0142a00c0a0000700006016840108a0142a00a0a0000700006016840108a0142a000070000600290016840108a0142a,
  0x8550172a00000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec0069000000014ec000ec00025000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000,
  0x6500006016ca0168a0088c008500000600040000600004000025000520000600025000520000600080000730000700006008ec00001008ec00025008ec00025008ec0089000000014ec000ec01854,
  0xac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00670016ca000060088c0168a0002000c8c0188c0088c0124a1242800006,
  0x10ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0047000894008550108a000ac01854008550124a1242800006000ac000250144a1442800006000ac00000014ac004ac010ac,
  0xc0a0000700006016840108a00a0a0000700006016840108a000070000600090000ac01854008550124a1242800006000ac000250144a1442800006000ac00000014ac004ac010ac000ac00000004ac,
  0x6016840108a00c0a0000700006016840108a00a0a0000700006016840108a000070000600290016840108a0142a0000700006016840108a0122a0000700006016840108a0000700006016840108a,
  0x124a1242800006000cc000250144a1442800006000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00490016840108a0122a0000700006016840108a00007,
  0xe60800006008ec00a90008cc0089001854008550124a1242800006000cc01854008550172a00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc006900185400855,
  0x6016c4016aa0168a0108a0000700006000900088c00a50000600008000025008cc00025008cc00045008cc000800000100006008ec0000100e6a0e60800006008ec0000100006008ec0000100e6a,
  0x290016c4016aa0168a0108a0142a0000700006016c4016aa0168a0108a0000700006016c4016aa0168a0108a0000700006016c4016aa0168a0108a00c0a0000700006016c40168a0108a00a0a00007,
  0x490016c4016aa0168a0108a0000700006016c4016aa0168a0108a0000700006016c4016aa0168a0108a00c0a0000700006016c40168a0108a00a0a0000700006016c4016aa0168a0108a0000700006,
  0x4ac010ac000ac00690000010124a1242800006000ac000250144a1442800006000ac00000014ac004ac010ac000ac00000004ac010ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac,
  0x60168a00e6a0e60800006008ac00890000010124a1242800006000ac000250144a1442800006000ac00000014ac004ac010ac000ac00000004ac010ac00000014ac004ac010ac000ac00000014ac,
  0x400002000c8c0188c0088c0124a12428000060002000c8c0188c0088c0144a14428000060002001c8c0088c00080000010000600cac008ac0002500006008ac0006500006016ca0168a008ac00025,
  0x60006c0000600040000400002001c8c0088c000250088c000250088c00a500185400855016ca000060088c0168a000250088c0185400855016ca0168a0088c008500144a0124a144281242800006,
  0x10ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00670016ca0088c0002000c8c0188c0088c000250088c00854124290085500006016ca0088c00850,
  0x25000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac004700089400855000060170a000ac016840000700006000ac0000600025000ac00000004ac,
  0x8cc000060002000ccc018cc008cc000060002001ccc008cc0000600025008cc00006008940085500006016ca008cc0000600a500002500006000250150a000060002500006000250000600250000ac,
  0xac000010124a1242800006000ac000010144a1442800006000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac004700088c00a5000060000400002000ccc018cc,
  0x60170a000ac0000100006000ac00006000010144a1442800006000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000025,
  0x88c0000100006000750006c016ca0168a00e6a0e608000060088c0085000006001000010000006000400002000c8c0188c0088c0002000c8c0188c0088c0002001c8c0088c000250088c0006000025,
  0xe6a0e6080000600000014ac004ac010ac000ac00e6a0e6080000600000014ac004ac010ac000ac00000014ac004ac010ac000ac00670016ca000060088c0168a0002000c8c0188c0088c0000100006,
  0xe6080000600000014ac004ac010ac000ac0047000894008550108a000ac018540085500e6a0e6080000600894000750006c0085500e6a0e6080000600894008550108a0185400855000060185400855,
  0x16840108a000070000600090000ac018540085500e6a0e6080000600894000750006c0085500e6a0e60800006018540085500006018540085500e6a0e6080000600000014ac004ac010ac000ac00e6a,
  0xa0a0000700006016840108a000070000600290016840108a0142a0000700006016840108a0122a0000700006016840108a0000700006016840108a00c0a0000700006016840108a00a0a0000700006,
  0x8550172a00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00690016840108a0122a0000700006016840108a0000700006016840108a00c0a0000700006016840108a,
  0xe60800006008cc00a90018540085500e6a0e60800006008cc0000100006008cc018540085500e6a0e60800006008cc0002500e6a0e60800006008cc0089000025000cc00001000060006c00006000cc,
  0xe6a0e608000060088c00a500006000080018540085500e6a0e60800006008cc00894000750006c0085500e6a0e60800006008cc0000100006008cc018540085500e6a0e60800006008cc0002500e6a,
  0x60108400c0a00007000060108400a0a00007000060108400007000060009000e6a00c6a0e6080c6080000600025000060088c0006c00006000710108a0088c00001000060088c00001000060006c,
  0x10ac000ac004900108400007000060108400e0a00007000060108400c0a00007000060108400a0a000070000601084000070000600290010840142a00007000060108400007000060108400e0a00007,
  0xac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0069000001000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac,
  0x88c000600006000060000800002001cac00cac008ac0002001cac008ac0002001cac008ac008940106c000750168a008ac0089000001000ac00025000ac00000004ac010ac000ac00000004ac010ac,
  0xc8c0188c0088c0124a1242800006000250088c0144a0124a1442812428000060002000c8c0188c0088c00850000060010000100000060010000006000400002000c8c0188c0088c0002000c8c0188c,
  0xac0089400855000060170a00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00670016ca0088c00020,
  0x4ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac004700089400855000060170a000ac000250124a1242800006000ac000250144a1442800006,
  0x60005300006000530000600a50000060185400855000060168a0000600111001110124a1242800006000510000600051000ac000250124a1242800006000ac000250144a1442800006000ac00000,
  0x100000250150a0006c00006018540085500006016ca000060011100006018540085500006016aa000060185400855000060168a0000600071000520000600025000060000600052000060025000053,
  0x6001000010000006001000000600025000060006c0000600001000060006c0000600855000060168a0000600100001000000600025000060006c000060004000060000600000100e6a0e60800006,
  0x700006016840108a0142a0000700006016840108a0142a00c0a0000700006016840108a0142a00a0a0000700006016840108a0142a000070000600090000060168a0000600111001110144a14428,
  0x16840108a0142a0000700006016840108a0142a00c0a0000700006016840108a0142a00a0a0000700006016840108a0142a000070000600290016840108a0142a0000700006016840108a0142a0122a,
  0xcc00000004cc010cc000cc0069000000014cc000cc00025000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00490016840108a0142a0122a0000700006,
  0x60025000006001110000600080000730000700006008cc00025008cc00025008cc00025008cc0089000000014cc000cc01854008550172a00000014cc004cc010cc000cc00000014cc004cc010cc,
  0x60010000100000060002500006000060010000025000060004000053000060002001ccc008cc00052000060002000ccc018cc008cc000520000600a5000053000060002500052000060002500052,
  0x8cc00052000060107400075008550108a008cc00052000060002000ccc018cc008cc000520000600a5001074000750085500006000520000600025000520000600025000520000600250000060168a,
  0x170a008cc000520000600001008cc00052000060002000ccc018cc008cc000520000600a500144a0124a1442812428000060010000100000060010000006000250000600006000400002000ccc018cc,
  0xec00000004ec010ec000ec004900002500001000060000600025000250002500290000250000600025000010000600006000250002500025000250009000052000060002500052000060025000854,
  0xec008540170a0000600000004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec0069000000014ec000ec00000014ec000ec00000004ec010ec000ec00000014ec004ec010ec,
  0x100006008ec000060000100006008ec0000600a90000010000600cec008ec00001008ec000010000600855016ca008ec0000100006008550168a00cec008ec0089000000014ec000ec00000014ec,
  0x900108a00006001110088c000250088c0144a0124a1442812428000060002000c8c0188c0088c00a50000600004000040000250005200006000800008000cec008ec000060008000cec008ec00006,
  0xc0a00007000060108400a0a000070000601084000070000600290010840142a00007000060108400007000060108400007000060108400c0a00007000060108400a0a0000700006010840000700006,
  0xac000250144a1442800006000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0049001084000070000601084000070000601084,
  0x124a1242800006000ac000250144a1442800006000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00690000250124a1242800006,
  0xc6a0e6080c6080000600cac008ac0002500c6a0c60800006008ac008940106c00075016ca0168a00e6a0e60800006008ac008940106c000750168a00e6a00c6a0e6080c60800006008ac0089000025,
  0x6000400002000c8c0188c0088c0124a12428000060002000c8c0188c0088c0144a1442800006001000010000006001000000600025000060088c0006c0000600080008940106c000750168a00e6a,
  0x8ac00a500008c000000148c0008c000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c004700144a0124a1442812428,
  0x6002500000601854008550168a000060011100111016ca008ac000250000600855016ca008ac016ca0002000cac018ac008ac008500009400075008550170a008ac00025008ac0002000cac018ac,
  0x670000400010000100000060010000006000250000600006000010000600006008550168a0000600100001000000600025000060000600040000250005200006000530000600025000060000600052,
  0x80a0011200007000060002500025000250004500090000000148c0048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c,
  0x8540172a0170a0150a010ea016ca010ca010aa0168a0142a0080a0011200007000060002500025000250004500290000250000600025008540442c0172a0170a010ea016ca010ca010aa0168a0142a,
  0x10ac000ac00000004ac010ac000ac00000004ac010ac000ac0069000000014ac000ac00000014ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac0049000025,
  0x8ac00006000800000600cac008ac0000600a90000010000600cac008ac00025008ac008540170a016ca008ac000010000600cac008ac0089000000014ac000ac00000014ac000ac00000014ac004ac,
  0x6000094008550170a0008c000000148c0008c000000148c0008c00080000800000600cac008ac00006000800000600cac008ac000060002500006008ac000060000100006008ac000060000100006,
  0x200004000040
]
private def s10 : State := State.mk 4 4791176391023070763872769238636834834174202 11930301363091993080834041396862666029444869 3249812183657809392627 12635148 43103370678 58902404534 2363490210343943147811 292733975779082268 5445847098889256656315426201155677457412 83441912337585486388456585334620928 9680453707 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 8, 2)]
private def w10 : List Nat := [
  0x4ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00670016ca0088c0172a0002000c8c0188c0088c008500144a0124a0000600018000060005100a2a0a20800006000310006c,
  0x10ac000ac00000004ac010ac000ac00470010b40088c0184c008550170a000ac00000014ac000ac00000014ac000ac010b40088c010750184c008550170a00000014ac004ac010ac000ac00000014ac,
  0x600250000b40088c010750184c008550170a008cc00052000060002000ccc018cc008cc000520000600a5000000014ac000ac00000014ac000ac00000014ac004ac010ac000ac00000014ac004ac,
  0x601704016ca016aa0168a000070000601704016ca016aa0168a00c0a000070000601704016ca016aa0168a00a0a000070000601704016ca016aa0168a00007000060009000006001110011100052,
  0xec00000014ec000ec00000014ec004ec000ec00000014ec004ec000ec016840108a0000700006004ec000ec0049001704016ca016aa0168a0144a000070000601704016ca016aa0168a0124a00007,
  0x18540085500006016ca008ec0008000cec008ec0089000000014ec000ec00000014ec000ec00000014ec004ec000ec00000014ec004ec000ec010840106a0000700006004ec000ec0069000000014ec,
  0x90000060185400855000060168a0000600111001110000600071000520000600100001000000600100000060002500006000060010000100000060002500006000060008000025008ec00025008ec,
  0x14ec004ec000ec0069000000014ec000ec00000014ec000ec00000014ec004ec000ec00000014ec004ec000ec00490000250002500025002900002500025016840080a00007000060002500025,
  0x6000060008000025018ec008ec0000600025018ec008ec00006018540085500006016ca018ec008ec000060089000000014ec000ec00000014ec000ec01684000070000600000014ec004ec000ec,
  0x45016c4016aa0168a00c0a001120000700006000450004500045000d000006001000010000006001000000600025000060000600113000070000600855000060168a0000600100001000000600025,
  0x4ec010ec000ec00000014ec004ec010ec000ec006d000000014ec000ec00000014ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec004d000045000450004500045002d000045,
  0x1442800006018ec0000600ad000025018ec00025018ec0002000cec018ec008d000000014ec000ec00000014ec000ec016c4016aa010aa0168a0108a00112000070000600000014ec004ec010ec000ec,
  0x6018ec000060000100006008550172a0142a00e2a144280e20800006018ec00006001000000600100000060000100006000750146a00e6a146480e60800006000c001cec0011100006000010142a,
  0x4cc010cc000cc00000004cc010cc000cc0047000052000060005300006002500088c0002000c8c0188c0088c00a500006000040000600006000060000250146a00e6a146480e60800006000c000001,
  0xcc00000004cc010cc000cc00000014cc004cc010cc000cc0067001704016ca016aa0168a0124a0000700006000cc00000014cc000cc00000014cc000cc00000014cc004cc010cc000cc00000014cc,
  0x10d4044ac0088c010750184c008550442c0172a010ea016ca010ca016aa010aa0168a0124a0080a0000700006000450004500090000060007100000014cc004cc010cc000cc00000014cc004cc010cc,
  0x4ec000ec0069000000014ec000ec00000014ec000ec00000014ec004ec000ec00000014ec004ec000ec004900004500006016840124a0080a00007000060004500045016ca00290000450004500006,
  0x60000100006018ec008ec0088c000060000100006018ec008ec0088c000060002500006018ec008ec0088c0000600a9000000014ec000ec00000014ec000ec00000014ec004ec000ec00000014ec,
  0x1704016ca016aa0168a0124a0000700006000cc00000014cc000cc00000014cc000cc000600006000060000010146a00e6a00c6a14648126480e6080c60800006000800000100006018ec008ec0088c,
  0x4ac010ac000ac00670016ca016aa0088c0002000c8c0188c0088c0002000c8c0188c0088c008500000600051000060005100006000510142a00e2a0e20800006000400004000040000400004000060,
  0x4700089400855000060170a000ac00025000ac00025000ac00140000ac008950106c000750170a00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac,
  0x172a0170a016ca016aa0168a000070000600000014cc004cc010cc000cc00630000ac00025000ac00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac,
  0x170a016ca0168a0142a00a0a0017200072000320000700006000330000600033000060023000020008540172a0170a016ca016aa0168a0142a001720003200007000060003300006002300003000854,
  0x108a000060011100a6a0a6080000600025000060006c00006000710088c0002000c8c0188c0088c00a500006000020008540172a0170a016ca016aa0168a0142a00172000070000600020008540172a,
  0x60108400a0a000070000601084000070000600290010840142a00007000060108400007000060108400e0a00007000060108400c0a00007000060108400a0a000070000601084000070000600090,
  0x25000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac004900108400007000060108400e0a00007000060108400c0a00007,
  0x6008ac0002001cac008ac0089000025000ac00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0069000025000ac,
  0x6000400002000c8c0188c0088c0002000c8c0188c0088c000600006000060001000010000006001000000600025000060006c0000600080000010000600cac008ac000010000600cac008ac00001,
  0x14ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00670016ca016aa0088c0002000c8c0188c0088c0002500006016ca0088c00850001110124a124280000600051,
  0x10ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0047000894008550170a000ac00001000ac00000014ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000,
  0x6000530000600a50000250005200006000250000600006000520000600250000060185400855000060168a000060011100001000ac00000014ac000ac00000014ac004ac010ac000ac00000004ac,
  0xcc00000014cc004cc010cc000cc00470000520000600025000060005200006002500088c00a500006000100001000000600025000060006c00006000400002000ccc018cc008cc000520000600053,
  0x14cc004cc010cc000cc00670008540172a0170a016ca016aa0168a0000700006000cc00001000cc00000014cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc,
  0x16aa0168a0108b0106a0000700006000cc00001000cc00000014cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000,
  0x70000601704016ca016aa0168a0108a00a0a000070000601704016ca016aa0168a0108a00007000060009000006000400002000c8c0188c0088c0002001c8c0088c000400006001704016ca010cb,
  0x60029001704016ca016aa0168a0108a0142a000070000601704016ca016aa0168a0108a0122a000070000601704016ca016aa0168a0108a00e0a000070000601704016ca016aa0168a0108a00c0a,
  0x70000601704016ca016aa0168a0108a00e0a000070000601704016ca016aa0168a0108a00c0a000070000601704016ca016aa0168a0108a00a0a000070000601704016ca016aa0168a0108a00007,
  0x690000250008c000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c0049001704016ca016aa0168a0108a0122a,
  0x88c00001000060088c00001000060088c00890000250008c000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c,
  0x10ac000ac00670016ca016aa0088c0002500006016ca0088c00850001110144a1442800006001000010000006001000000600025000060006c0000600080000010000600c8c0088c000010000600c8c,
  0x47000894008550170a000ac00000014ac000ac00025000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac,
  0x25000520000600025000520000600250000ac00000014ac000ac00025000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac,
  0x4ac010ac000ac00000014ac004ac010ac000ac004700088c00a5000060000400002000ccc018cc008cc00052000060002001ccc008cc000520000600001008cc000520000600a50000250005200006,
  0x4ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000025000ac00000014ac000ac00025000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac,
  0x60009000006000400002000c8c0188c0088c0002001c8c0088c0006000025000060170a000ac00000014ac000ac00025000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac,
  0x16aa0168a0108a0142a00e0a000070000601704016ca016aa0168a0108a0142a00c0a000070000601704016ca016aa0168a0108a0142a00a0a000070000601704016ca016aa0168a0108a0142a00007,
  0x108a0142a00a0a000070000601704016ca016aa0168a0108a0142a00007000060029001704016ca016aa0168a0108a0142a000070000601704016ca016aa0168a0108a0142a000070000601704016ca,
  0x8c0049001704016ca016aa0168a0108a0142a000070000601704016ca016aa0168a0108a0142a00e0a000070000601704016ca016aa0168a0108a0142a00c0a000070000601704016ca016aa0168a,
  0x48c0108c0008c000000148c0048c0108c0008c00690000000148c0008c000250008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c,
  0x80000010000600c8c0088c000010000600c8c0088c00001000060088c00001000060088c00890000000148c0008c000250008c000000148c0048c0108c0008c000000048c0108c0008c000000148c,
  0xc8c0188c0088c000250088c00a5000025016ca016aa0088c0002000c8c0188c0088c0002500006016ca0088c008500144a0124a1442812428000060010000100000060010000006000250000600006,
  0x88c00a5000025016ca016aa0088c0002500006016aa0088c008500144a0124a144281242800006000400004000040000250005200006000530000600025000060170a0005200006002500088c00020,
  0x144a0124a1442812428000060002500006016ca0088c0144a0124a1442812428000060002000c8c0188c0088c0085000006000400004000040000400002500052000060005300006002500088c00025,
  0x4ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00670016ca016aa0088c0002000c8c0188c0088c0124a12428000060002000c8c0188c0088c,
  0xac00000004ac010ac000ac004700089400855000060170a000ac000010124a1242800006000ac000250144a1442800006000ac00140000ac008950106c000750170a00000004ac010ac000ac00000,
  0x14cc004cc010cc000cc0063000006000510000600051000ac000010124a1242800006000ac000250144a1442800006000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac,
  0x700006000330000600033000060023000020008540172a0170a016ca016aa0168a0142a0017200032000070000600033000060023000030008540172a0170a016ca016aa0168a000070000600000,
  0x14428124280000600040000250144a0124a14428124280000600020008540172a0170a016ca016aa0168a0142a00172000070000600020008540172a0170a016ca0168a0142a00a0a001720007200032,
  0x60005100006001110088c0002000c8c0188c0088c0144a0124a144281242800006000250088c0144a0124a1442812428000060002000c8c0188c0088c00a50000600004000040000250144a0124a,
  0x1242800006000ac000250144a1442800006000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac0047000006001110000600051,
  0x11100000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000045000060170a000ac000010124a,
  0x100000060006000045000060170a000ac000010124a1242800006000ac000250144a1442800006000ac001000002500006000ac0006c00006000400004500006000530000600045000060025000006,
  0x2000c8c0188c0088c0144a1442800006001000010000006001000000600025000060006c000060004000040000250144a0124a14428124280000600040000250144a0124a14428124280000600100,
  0x2000020000400004000040000400002000c8c0188c0088c0124a1242800006
]
private def s11 : State := State.mk 4 4791176391023070763872769238636834834174202 11930304021547826194340758675801599505379077 3254422743776329937907 12635148 43103370678 58902404534 2368100770462463693091 292733975779082268 5448505554722370163032705140089153391620 83441912337585486388456585334620928 10737418315 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 10, 2)]
private def w11 : List Nat := [
  0x188c0088c00a5000e2a0e208000060003100c2a0c2080000600031008540152a0150a014ea014ca014aa0000600006016ca016aa0168a000070000600156000060005100a2a0a20800006000310006c,
  0xc8c0188c0088c0002000c8c0188c0088c0085000001000060006c0152a0150a014ea014ca014aa0000600006016ca016aa0168a00007000060088c000250088c0002000c8c0188c0088c0002000c8c,
  0x4ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00470000060005100001000060006c0152a0150a014ea014ca014aa0000600006016ca016aa0168a00007000060088c00020,
  0xac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac006700004000025000060002500006000250000600250000ac00025000ac00000,
  0xc8c0188c0088c00a500000600151001510000600051000060004000040000250172a0170a0124a0104a00006000600004000025000060002500006000250000600250000ac01684000070000600025,
  0x14ac004ac010ac000ac00470000060168a0002001c8c0088c000250088c0002000c8c0188c0088c008500002001c8c0088c00001000060088c000060088c0002000c8c0188c0088c000250088c00020,
  0xc0a00007000060168400a0a000070000601684000070000600090000ac008940085500006000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000,
  0x700006014840102a00007000060148400007000060148400c0a00007000060148400a0a000070000601484000070000600290016840000700006016840102a000070000601684000070000601684,
  0x10cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0069000025000cc00025000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0049001484,
  0x250000601484000070000600250008cc00040000250000600025000060002500006000250000600250008cc0089000894008550172a00001000cc008550170a00000004cc010cc000cc00000004cc,
  0x4ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac006700008000025008cc0004000025000060002500006,
  0x600290016840000700006016840102a00007000060168400007000060168400c0a00007000060168400a0a000070000601684000070000600090000ac008940006c0085500006000ac00025000ac,
  0x10cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00490014840000700006014840102a00007000060148400007000060148400c0a00007000060148400a0a00007000060148400007,
  0x250000600250008cc0089000025000cc00025000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0069000894008550172a00001000cc008550170a00000004cc,
  0x250088c0002000c8c0188c0088c00a500000600040000600008000025008cc0004000025000060002500006000250000600073000070000600250008cc00040000250000600025000060002500006,
  0x60168a00006000710000600025000060006c0000600006016ca00006000510002001c8c0088c000250088c0002000c8c0188c0088c008500002001c8c0088c000250088c0002000c8c0188c0088c,
  0x6001400000600025000060006c000060004000040000250172a0124a0104a104280000600060000600006500e6a0e6080000600025000060006c0000600006016ca0000600025000060006c00006,
  0x60088c00001000060088c0002000c8c0188c0088c008500148400007000060088c00120000060088c0002000c8c0188c0088c00001000060088c0002000c8c0188c0088c00a50000060014000140,
  0xa0a0000700006014840000700006002900168400007000060168400007000060168400007000060168400c0a00007000060168400a0a000070000601684000070000600090000060168a0148400007,
  0x4ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac004900148400007000060148400007000060148400007000060148400c0a000070000601484,
  0xe60800006008ac0089000025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0069000025000ac00025000ac00000,
  0x188c0088c00a500124a0104a10428000060014000140000060014000006001400000600025000060006c0000600040000800000100006008ac00001000060006c00e6a0e60800006008ac0002500e6a,
  0x250005200006002500172a008540172a0170a016ca016aa0168a0124a00007000060088c0002000c8c0188c0088c00850008540172a0170a016ca016aa0168a0124a00007000060088c0002000c8c,
  0x14ca014aa0000600006016ca016aa0168a00007000060088c0002000c8c0188c0088c0002500006016ca0088c0002000c8c0188c0088c00850000060003100e2a0e2080000600040000400004000040,
  0xac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00470016ca0088c00001000060088c0006c0152a0150a014ea,
  0x2000ccc018cc008cc000060002000ccc018cc008cc000060002500006016ca008cc000060002000ccc018cc008cc0000600a500002500006000250000600025000060002500006000250000600250,
  0x10ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000040016840000700006008cc0000600894008550172a008cc00006,
  0x2500006016ca008cc000060002000ccc018cc008cc0000600a500002500006000250000600025000060002500006000250000600250000ac01684000070000600025000ac00025000ac00000004ac,
  0x4ac010ac000ac004700088c0002000c8c0188c0088c00a500006000040016840000700006008cc0000600894008550172a008cc000060002000ccc018cc008cc000060002000ccc018cc008cc00006,
  0x4ac010ac000ac00000014ac004ac010ac000ac0067000025000ac0000100006000ac000010124a00006000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac,
  0xc8c0188c0088c0006000025000ac016c4016aa0168a00007000060000100006000ac000010124a00006000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac,
  0x6000510000600051001510000600051000060004000001000060006c0152a0150a014ea014ca014aa0000600006016ca016aa0168a00007000060088c000250088c0002000c8c0188c0088c00020,
  0x14000006008b4008550150a000060006c00006008b4008550000600151000060168a0000600151016ca008ac0005200006000530000600850002500002001c8c0088c0002000c8c0188c0088c00a50,
  0x250088c008500002001c8c0088c0002000c8c0188c0088c000250088c00a500104a1042800006000400002001cac008ac000520004000140001400000600140000060168400007000060014000006,
  0x4000140001400000600140000060168400007000060004001684000070000600052000060168400007000060005200006002500000600894008550168a0000600151016ca0088c0002001c8c0088c,
  0xa5000053000060168400c0a00007000060005200006002500000600894008550168a0000600151016ca0088c0002001c8c0088c000010000600855016ca0088c008500104a10428000060005100006,
  0x10ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac004700088c00a500014000140000060014000006016840000700006000400002001cac008ac000520000600053000060005300006,
  0x14ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000025000ac00025000ac00000014ac000ac00000014ac004ac,
  0x88c00854016ca0088c008500002001c8c0088c000250088c000250088c00a500124a0104a124281042800006000400002001c8c0088c0002000c8c0188c0088c0006000025000ac00025000ac00000,
  0x7000060088c0002000c8c0188c0088c00001000060088c0002500e6a0e608000060088c00a5000006000400004000025000520000600025000520000600250016ca0088c0002001c8c0088c00025,
  0xc0a00007000060168400a0a000070000601684000070000600090016ca000060088c0168a0148400007000060088c00001000060088c0000100006016ca0168a00e6a0e608000060088c0085001484,
  0xac00000014ac004ac010ac000ac004900148400007000060148400007000060148400c0a00007000060148400a0a00007000060148400007000060029001684000070000601684000070000601684,
  0x4ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0069000025000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac,
  0x6001400014000006001400000600025000060006c016ca0000600040000800000100006008ac00001000060006c00e6a0e60800006008ac0002500e6a0e60800006008ac0089000025000ac00000,
  0x152a0150a014ea014ca014aa0000600006016ca016aa0168a00007000060088c0002000c8c0188c0088c0124a1242800006000250088c0124a0104a1242810428000060002000c8c0188c0088c00a50,
  0x60088c0006c0152a0150a014ea014ca014aa0000600006016ca016aa0168a00007000060088c000250088c0124a0104a1242810428000060002000c8c0188c0088c0085000001000060088c0006c,
  0x14cc000cc00000014cc004cc000cc00000014cc004cc000cc00000014cc004cc000cc00000014cc004cc000cc004b00104a1042800052000060005100006000510000600250016ca0088c00001,
  0xccc008cc008b00168400a0a00152000070000600025000cc00000014cc000cc00000014cc004cc000cc00000014cc004cc000cc00000014cc004cc000cc00000014cc004cc000cc006b000025000cc,
  0x8cc00006000a000ccc008cc0000600ab0000a0000a0000a0000a0000a0000a0000a0000b000006016840148a00a0a0000700006008cc00025008cc0089400855016ca008cc016840148b0000700006,
  0x600151001510124a124280005200006000250124a0104a12428104280005200006000250124a0104a12428104280005200006000a0000a000ccc008cc0000600025008cc000060089400855016ca,
  0x67000025000cc00000014cc000cc00001000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc004700000600894008550168a,
  0x6000025000cc00000014cc000cc00001000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc,
  0x188c0088c00a500124a0104a12428104280000600040000400014000140000060014000006001400000601684000070000600894008550168a000060014000140000060014000006016840000700006,
  0x16ca0088c008540172a0170a016ca016aa0168a00007000060088c00854016ca0088c0002000c8c0188c0088c00850008540172a0170a016ca016aa0168a00007000060088c000250088c0002000c8c,
  0x172a0170a0002001c8c0088c0002000c8c0188c0088c008500002001c8c0088c0002000c8c0188c0088c00a50001510124a0104a0000600040000400004000025000520000600025000520000600250,
  0x170a016ca016aa0168a0148a0124a0104a00007000060088c0002000c8c0188c0088c0002000c8c0188c0088c008500002500025000250025000006000400004000025000520000600250016ca0088c,
  0x168a0000700006001560000600051000060005100e2a0e208000060004000040001400014000006001400000600025000060172a0170a016ca000060004000025016ca0088c0172a0170a008540172a,
  0xac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac004700088c00a50008540152a0150a014ea014ca014aa0000600006016ca016aa,
  0x6000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000025000ac000010124a1242800006,
  0x152a0150a014ea014ca014aa0000600006016ca016aa0168a00007000060088c0002000c8c0188c0088c0002000c8c0188c0088c0006000025000ac016c4016aa0168a0000700006000010124a12428,
  0x600006016ca016aa0168a00007000060088c0002000c8c0188c0088c00040016c4014cb016aa0168a00c8b0000700006000530000600053000060025000006016ca0088c0085000001000060006c,
  0xac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00470016ca016aa0088c00001000060088c0006c0152a0150a014ea014ca014aa,
  0x10ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac006700004000025000060002500006000250000600250000ac00025,
  0x16ca016aa0168a00007000060088c000010088c008500124a0104a12428104280000600040000600004000025000060002500006000250000600250000ac01684000070000600025000ac00000004ac,
  0x88c00a500104a10428000060005100006000510000600051000060004000040008540172a0170a016ca016aa0168a00007000060088c000250088c00a5000025016ca016aa0088c008540172a0170a,
  0x600850008940106c00075008550172a0170a016ca016aa0168a000520000600053000060005300006002500170a016ca016aa0168a00007000060088c0002000c8c0188c0088c0002000c8c0188c,
  0x16ca016aa0168a000520000600053000060005300006002500170a016ca016aa0168a00007000060088c0002000c8c0188c0088c0085000040008540172a0170a016ca016aa0168a000520000600053,
  0xc8c0188c0088c0002000c8c0188c0088c008500124a0104a124281042800006000400004000025000520000600025000520000600250016ca016aa0088c00040008940106c00075008550172a0170a,
  0x170a016ca016aa0168a00007000060088c0002000c8c0188c0088c0002000c8c0188c0088c00a5000025016ca016aa0088c001600088c000750172a0170a016ca016aa0168a00007000060088c00020,
  0x88c000750172a0170a016ca016aa0168a00007000060088c000010088c0002000c8c0188c0088c008500124a0104a12428104280000600040017440172a0170a016ca016aa0168a00006000750172a,
  0x40000400004000040017440172a0170a016ca016aa0168a00006000750172a0170a016ca016aa0168a00007000060088c000250088c0002000c8c0188c0088c00a5000025016ca016aa0088c00160,
  0x20
]
set_option maxHeartbeats 0 in
private lemma start0 : subLeaves9.take 6 = [s4, s5, s6, s7, s10, s11] := by decide +kernel

set_option maxHeartbeats 0 in
private lemma out0 : ∃ certs : List PackedStream, checkStates (subLeaves9.take 6) certs = true := by
  have h0 : chkP s0 2589 w0 [] = true := by decide +kernel
  have r0 : CanRefute s0 := chkP_sound h0 (List.forall_mem_nil _)
  have h1 : chkP s1 2698 w1 [] = true := by decide +kernel
  have r1 : CanRefute s1 := chkP_sound h1 (List.forall_mem_nil _)
  have h2 : chkP s2 3181 w2 [s0, s1] = true := by decide +kernel
  have r2 : CanRefute s2 := chkP_sound h2 (List.forall_mem_cons.mpr ⟨r0, List.forall_mem_cons.mpr ⟨r1, List.forall_mem_nil _⟩⟩)
  have h3 : chkP s3 4395 w3 [] = true := by decide +kernel
  have r3 : CanRefute s3 := chkP_sound h3 (List.forall_mem_nil _)
  have h4 : chkP s4 2294 w4 [s2, s3] = true := by decide +kernel
  have r4 : CanRefute s4 := chkP_sound h4 (List.forall_mem_cons.mpr ⟨r2, List.forall_mem_cons.mpr ⟨r3, List.forall_mem_nil _⟩⟩)
  have h5 : chkP s5 5 w5 [] = true := by decide +kernel
  have r5 : CanRefute s5 := chkP_sound h5 (List.forall_mem_nil _)
  have h6 : chkP s6 4 w6 [] = true := by decide +kernel
  have r6 : CanRefute s6 := chkP_sound h6 (List.forall_mem_nil _)
  have h7 : chkP s7 4 w7 [] = true := by decide +kernel
  have r7 : CanRefute s7 := chkP_sound h7 (List.forall_mem_nil _)
  have h8 : chkP s8 2765 w8 [] = true := by decide +kernel
  have r8 : CanRefute s8 := chkP_sound h8 (List.forall_mem_nil _)
  have h9 : chkP s9 4035 w9 [s8] = true := by decide +kernel
  have r9 : CanRefute s9 := chkP_sound h9 (List.forall_mem_cons.mpr ⟨r8, List.forall_mem_nil _⟩)
  have h10 : chkP s10 2029 w10 [s9] = true := by decide +kernel
  have r10 : CanRefute s10 := chkP_sound h10 (List.forall_mem_cons.mpr ⟨r9, List.forall_mem_nil _⟩)
  have h11 : chkP s11 2273 w11 [] = true := by decide +kernel
  have r11 : CanRefute s11 := chkP_sound h11 (List.forall_mem_nil _)
  apply exists_states
  rw [start0]
  exact List.forall_mem_cons.mpr ⟨r4, List.forall_mem_cons.mpr ⟨r5, List.forall_mem_cons.mpr ⟨r6, List.forall_mem_cons.mpr ⟨r7, List.forall_mem_cons.mpr ⟨r10, List.forall_mem_cons.mpr ⟨r11, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 :=
  out0
