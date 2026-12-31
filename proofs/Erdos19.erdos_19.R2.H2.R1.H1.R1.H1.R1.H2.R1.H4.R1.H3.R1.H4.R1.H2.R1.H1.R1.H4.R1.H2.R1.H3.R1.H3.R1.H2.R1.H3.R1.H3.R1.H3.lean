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

private def s0 : State := State.mk 4 7581491135160768271814506874642713417044218 14717895177522635778633999690197619828633349 3286129211070104941555 12635148 44110040502 50312437174 2363490210343943147811 292733975779082268 5445847098889256656315426201155677457412 83441912337585486388456585334620928 9680453707 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 8, 2)]
private def w0 : List Nat := [
  0x188c0088c008500108400007000060188c0088c001200188c0088c0002001c8c0088c000250188c0088c0002000c8c0188c0088c00a5000156000060011100111000060005100c2a0c2080000600031,
  0x100006000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac004700144b0088c001400188c0088c000250188c0088c0002000c8c,
  0xac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00670010840000700006000ac010840000700006,
  0x1504010ca016aa0168a0000700006000250188c0088c0002000c8c0188c0088c00850000060006c008550000601854008550004000060010840106a0000700006000ac0108400007000060000100006,
  0x1000000600040017440150a010ca016aa0168a00007000060188c0088c00001000060188c0088c0002001c8c0088c000250188c0088c0002000c8c0188c0088c00a50016840144b00007000060088c,
  0x88c0002001c8c0188c0088c01854008550108a0088c0002001c8c0188c0088c0002001c8c00c8c0188c0088c00a500146a0126a00e6a0e6080000600025000060006c0085500006000710000600100,
  0x14ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac006700002001c8c0188c0088c0002001c8c0188c0088c0002001c8c00c8c0188c0088c008500002001c8c0188c,
  0x400006000040000250000600025000060002500006000250000600250000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0047001854008550108a000ac01854008550108a00000,
  0x600a50016840144a00112000520000700006018540000600052000060025000855000060088c0002000c8c0188c0088c008500144a0124a000060010000100000060010000006000600006000060,
  0x400004001084001120000700006008550174a00052000060005300006002500088c0002000c8c0188c0088c00a5000040010840144a00c0a00a0a001120000700006008ac00052000060011300052,
  0x14ac004ac010ac000ac00670016ca0088c0108400007000060088c0002000c8c0188c0088c00045016ca0088c0085000006001110000600051001110122a000060003100e2a0e208000060004000040,
  0x144b0000700006008550108a000ac00025000ac0000100006000ac00006000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000,
  0x108a000070000600090000ac00025000ac0000100006000ac00006000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0047001084,
  0xa0a0000700006016840108a000070000600290016840108a0000700006016840108a0000700006016840108a00e0a0000700006016840108a00c0a0000700006016840108a00a0a000070000601684,
  0x25000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00490016840108a0000700006016840108a00e0a0000700006016840108a00c0a0000700006016840108a,
  0x250000600025000060002500006000250000600250008cc0089001854008550000600025000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0069000025000cc,
  0x600008000025008cc00025008cc00025008cc000400000100006008ec000060002000cec018ec008ec000060002001cec008ec000060002000cec018ec008ec000060000100006008ec0000600a50,
  0xac000060012000006000ac0146a0000600000004ac010ac000ac0146a0000600000004ac010ac000ac00000014ac004ac010ac000ac0146a0000600000014ac004ac010ac000ac004700088c00a50,
  0x4ac010ac000ac0146a0000600000004ac010ac000ac00000014ac004ac010ac000ac0146a0000600000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000045000ac0000100006,
  0x88c00850000060006c0000600040000250088c0002000c8c0188c0088c0002001c8c0088c0002000c8c0188c0088c00060000250108a000ac0000100006000ac000060012000006000ac0146a00006,
  0x188c0088c000400002500006000530000600025000060005300006002500088c00a50016840144b000070000600855016ca0088c0168400007000060088c0002000c8c0188c0088c0000100855016ca,
  0x2001c8c0088c0002000c8c0188c0088c0144a0124a12428000060002000c8c0188c0088c00a500000600100001000000600040000250088c0002000c8c0188c0088c0002001c8c0088c0002000c8c,
  0x16ca0088c00001000060088c0124a12428000060002000c8c0188c0088c0144a0124a12428000060002000c8c0188c0088c00850000250088c0124a12428000060002000c8c0188c0088c0144a00006,
  0x1242800006000ac01854008550144a00006000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00670,
  0x144a00006000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00470016840108b0144b0000700006008550170a000ac000010124a,
  0x1854008550144a0124a124280000601854008550144a0000600040000250005200006000250005200006002500124a1242800006000510000600051000ac000010124a1242800006000ac0185400855,
  0x40000400002001c8c0088c000250088c0002000c8c0188c0088c00a500185400855016ca000060088c00025016ca0088c0002000c8c0188c0088c008500144a0124a1242800006000400006000040,
  0x16ca016aa0168a0108a00e0a000070000601704016ca016aa0168a0108a00c0a000070000601704016ca0168a0108a00a0a000070000601704016ca016aa0168a0108a0000700006000900000600040,
  0x70000601704016ca0168a0108a00a0a000070000601704016ca016aa0168a0108a00007000060029001704016ca016aa0168a0108a000070000601704016ca016aa0168a0108a000070000601704,
  0x8c000000048c0108c0008c000000148c0048c0108c0008c0049001704016ca016aa0168a0108a000070000601704016ca016aa0168a0108a00e0a000070000601704016ca016aa0168a0108a00c0a,
  0x8c000450008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00690000250008c000450008c000000048c0108c0008c000000048c0108c,
  0x108a008ac0002001cac00cac018ac008ac0002001cac008ac0002000cac018ac00a5001084000070000600025000250002500025010840000700006002500146a00c6a0c608000060088c0089000025,
  0x60006c00006000800002500c6a0c608000060088c000250146a00c6a0c6080000600c8c0088c00025016ca0146a000060088c000400002001cac008ac0002001cac00cac018ac008ac0185400855,
  0x4ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00470000060005100006000510088c0002000c8c0188c0088c00a50001110142a00006001000010000006001000000600045,
  0x10ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00670001000010000006000250000600006000450000600111000ac000250124a00006000ac0000100006000ac00000014ac,
  0x16ca010cb016aa010ab0168a0108b0142a00007000060005300006016840142a0000700006002500170a000ac000250124a00006000ac0000100006000ac00000014ac004ac010ac000ac00000004ac,
  0x88c0002001c8c0088c0002000c8c0188c0088c0004000040000250144a0124a144280000600040000250144a0124a14428000060006000040008d400855016ca008cc0000600053000060085001704,
  0x188c0088c0010000100000060168400c8b1442900007000060006c00855000060004500006000450000600111016ca0088c0002000c8c0188c0088c008500002000c8c0188c0088c000010000600006,
  0x4ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000006001110000600051016ca0088c0002000c8c0188c0088c0002000c8c,
  0x10ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0047000894008550108a000ac00025000ac00120010ac000b5000ac0000600000004ac010ac000ac,
  0x25000032000060003000230010840142a00007000060000100006000cc00000014cc004cc010cc000cc0063000006000510000600051000ac00025000ac00120010ac000b5000ac0000600000004ac,
  0x6000330000600040000250005200006000250000600052000060025000032000060003000020010840142a0017200032000070000600033000060004000025000520000600025000060005200006,
  0x1854008550144a144280000600040000250005200006000250005200006002500124a0000600020010840142a00172000070000600025000060005200020010840142a00c0a00172000720003200007,
  0x700006016840108a0142a0000700006016840108a0142a00e0a0000700006016840108a0142a00c0a0000700006016840108a0142a00a0a0000700006016840108a0142a00007000060009000006,
  0x16840108a0142a0000700006016840108a0142a00e0a0000700006016840108a0142a00c0a0000700006016840108a0142a00a0a0000700006016840108a0142a000070000600290016840108a0142a,
  0x4cc010cc000cc00000014cc004cc010cc000cc00690000250124a00006000cc0000100006000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00490,
  0x8000025008cc00045008cc00025008cc0004001854008550144a1442800052000060004500006000450000600250008cc008900185400855000060000100006000cc00000014cc004cc010cc000cc,
  0xac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000006001000010000006008940006c0085500006000600004001854008550144a0124a1442800006,
  0x4ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0047000894008550170a000ac000250124a00006000ac0000100006000ac00000004ac010ac000ac00000014ac004ac010ac,
  0x250089400855000060002500025000250000600025000900005200006002500124a00006000510000600051000ac000250124a00006000ac0000100006000ac00000004ac010ac000ac00000014ac,
  0x69000025000ec00000014ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec004900002500894008550000600025000250002500290018540085500006,
  0x8ec00025008ec00073000070000600cec008ec0089001854008550000600000014ec000ec00894008550000600000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec,
  0x16840142a0080a001120000700006000250002500025000250009000052000060008000894008550000600894008550000600894008550000600894008550000600a900000100cec008ec0002500cec,
  0xec0069000025000ec00000014ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec0049000025000250002500025000250029001854008550000600025,
  0xcec008ec00025008ec0002500cec008ec0089001854008550000600000014ec000ec016840142a00112000070000600000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec,
  0x8550144a0124a144280000601854008550144a144280000600040000800000100006008ec000060002001cec008ec000060008000cec008ec0000600025008ec0000600a900000100cec008ec00025,
  0x8c0126a00006000000048c0108c0008c0126a00c6a0c60800006000000148c0048c0108c0008c0047000006001110000600040000400004001854008550144a0124a1442800006000600004001854,
  0x148c0048c0108c0008c00670000450008c00001000060008c0126a00c6a0c6080000600120000060008c00c6a0c60800006000000048c0108c0008c0126a00c6a0c60800006000000048c0108c,
  0x450004500045002500108a000000048c0108c0008c0126a00c6a0c60800006000000048c0108c0008c0126a00006000000048c0108c0008c0126a00c6a0c60800006000000148c0048c0108c0008c,
  0x8b40008c0106c0007500855016ca008ac0002000cac018ac008ac0002000cac018ac008ac0185400855016ca0126a00006008ac0002000cac018ac008ac00850000450004500006010840000700006,
  0x6001000000600045000060006c0000600100001000000600045000060006c0000600060000450108a0008c00001000060008c0126a00c6a0c6080000600120000060008c00c6a0c6080000600040,
  0x8ac00006000530000600850000450000600053000060004500006002500088c00a50000060005101854008551522800006124290013600006001110011100006000510142a0122a000060010000100,
  0x600051016ca0088c0002000c8c0188c0088c00040000450000600053000060004500006002500088c008500002000c8c0188c0088c0002000c8c0188c0088c0002001c8c0088c0004000025016ca,
  0x120000cc0000600000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00670000520000600250,
  0xcc00120000cc0000600000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00470010840142a0000700006000cc00025000cc,
  0x106a0142a0000700006016840106a0142a0000700006016840106a0142a0000700006016840106a0142a00c0a00007000060000200006016840106a0142a0000700006000900000600111000cc00025,
  0xec00000014ec004ec010ec000ec00490010840106a0142a0000700006010840106a0142a0000700006010840106a0142a00c0a00007000060000200006010840106a0142a00007000060029001684,
  0x600120000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec0069000025000ec00120000ec00000014ec004ec010ec000ec00000014ec004ec010ec,
  0x700006016840106a0142a000070000600090000060011100006000800000100006008ec0000100006008ec0000100006008ec0008000001000060090c00001000060090c00a90008900185400855,
  0x6010840106a0142a000070000600290016840106a0142a0000700006016840106a0142a0000700006016840106a0142a0000700006016840106a0142a00c0a0000700006016840106a0142a00a0a,
  0x14ec004ec010ec000ec00000014ec004ec010ec000ec00490010840106a0142a0000700006010840106a0142a0000700006010840106a0142a00c0a0000700006010840106a0142a00a0a00007,
  0x185400855000060000100006000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec0069000025000ec0000100006000ec00000014ec004ec010ec000ec,
  0xcc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000052000060006000100008540150a00006008540150a000060008000025008ec00025008ec00025008ec00025008ec00890,
  0xcc00000014cc004cc010cc000cc0047000894008550108a000cc00025000cc0000100006000cc00006000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc,
  0x200006016840108a0142a0000700006000900000600111000cc00025000cc0000100006000cc00006000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc,
  0xc0a00007000060000200006016840108a0142a000070000600290016840108a0142a0000700006016840108a0142a0000700006016840108a0142a0000700006016840108a0142a00c0a0000700006,
  0x10ec000ec0069000025000ec0000100006000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00490016840108a0142a0000700006016840108a0142a,
  0x8ec0008000120000060090c00001000060090c00001000060090c00a90008900185400855000060000100006000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec,
  0x4ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac006700124a0000600040000600010000006008940085500006000800000100006008ec0000100006008ec0000100006,
  0xac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0047000894008550108a000ac00025000ac00000014ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac,
  0xc0a0000700006016840108a0142a00a0a0000700006016840108a0142a000070000600090000520000600250000ac00025000ac00000014ac000ac00000004ac010ac000ac00000014ac004ac010ac,
  0x16840108a0142a00a0a0000700006016840108a0142a000070000600290016840108a0142a0000700006016840108a0142a0122a0000700006016840108a0142a00e0a0000700006016840108a0142a,
  0x25000ec00000014ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00490016840108a0142a0122a0000700006016840108a0142a00c0a0000700006,
  0x60008000025008ec00001008ec00025008ec00025008ec0089001854008550000600000014ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00690,
  0x4ac010ac000ac00000014ac004ac010ac000ac00670016ca0088c0002000c8c0188c0088c0124a0000600065016ca0088c00850000060004001854008550144a144280000600060000400002500052,
  0xac0047000894008550108a000ac000250124a00006000ac01854008550144a1442800006000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac,
  0x124a0000600051000ac000250124a00006000ac01854008550144a1442800006000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac,
  0x142a0000700006016840108a0142a0122a0000700006016840108a0142a0000700006016840108a0142a00c0a0000700006016840108a0142a00a0a0000700006016840108a0142a000070000600090,
  0x490016840108a0142a0122a0000700006016840108a0142a0000700006016840108a0142a00c0a0000700006016840108a0142a00a0a0000700006016840108a0142a000070000600290016840108a,
  0x4cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0069000025000cc00000014cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc,
  0x8cc00025008cc000400002000cec018ec008ec00052000060005300006000530000600a5000025000520000600025000520000600250008cc0089001854008550000600000014cc000cc00000014cc,
  0x16c4016aa0168a0108a00c0a0000700006016c40168a0108a00a0a0000700006016c4016aa0168a0108a0000700006000900088c00a500006001854008550144a14428000060008000025008cc00025,
  0x16c40168a0108a00a0a0000700006016c4016aa0168a0108a000070000600290016c4016aa0168a0108a0142a0000700006016c4016aa0168a0108a0000700006016c4016aa0168a0108a0000700006,
  0x4ac010ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00490016c4016aa0168a0108a0000700006016c4016aa0168a0108a0000700006016c4016aa0168a0108a00c0a0000700006,
  0x4ac010ac000ac00000004ac010ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00690000250124a00006000ac000010144a1442800006000ac00000014ac004ac010ac000ac00000,
  0x2001c8c0088c000800000100e6a0e60800006008ac0002500006008ac00065016ca008ac0002500e6a0e60800006008ac00890000250124a00006000ac000010144a1442800006000ac00000014ac,
  0x250088c00a500185400855016ca0088c000250088c0185400855016ca0088c008500144a0124a1442800006000400002000c8c0188c0088c0124a000060002000c8c0188c0088c0144a1442800006,
  0x900088c00a500089400855016ca0088c0002000c8c0188c0088c000250088c0168400c8b14429000070000600855016ca0088c00850000060006c0000600040000400002001c8c0088c000250088c,
  0x4ac010ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac004900002500025008550150a0002500025000250004500290000250085500006000250002500025000250002500045,
  0xac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00690000250124a1242800006000ac0000100006000ac00000004ac010ac000ac,
  0xa90000010000600cac008ac00025008ac0168414429000070000600855016ca008ac0000100e6a0e6080000600cac008ac008900000100006000ac00855000060000100006000ac000250085500006,
  0xc8c0188c0088c0002001c8c0088c000250088c00080000800000600cac008ac00006000800000600cac008ac000060002001cac008ac000060000100006008ac00006000800000600cac008ac00006,
  0x14ac004ac010ac000ac00670016ca0088c0002000c8c0188c0088c00001000060088c0185400855016ca00e6a0e608000060088c0085000006001000010000006000400002000c8c0188c0088c00020,
  0xe60800006018540085500e6a0e6080000600894008550108a018540085500006018540085500e6a0e6080000600000014ac004ac010ac000ac00e6a0e6080000600000014ac004ac010ac000ac00000,
  0xe60800006018540085500006018540085500e6a0e6080000600000014ac004ac010ac000ac00e6a0e6080000600000014ac004ac010ac000ac0047000894008550108a000ac008940006c0085500e6a,
  0x16840108a0142a0000700006016840108a0142a00c0a0000700006016840108a0142a00a0a0000700006016840108a0142a000070000600090000ac008940085500e6a0e60800006018540085500e6a,
  0x108a0142a0000700006016840108a0142a00c0a0000700006016840108a0142a00a0a0000700006016840108a0142a000070000600290016840108a0142a0000700006016840108a0142a0000700006,
  0xe60800006008cc00890010840000700006000cc008550000600025000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00690016840108a0142a000070000601684,
  0x100006008cc018540085500e6a0e60800006008cc0002500e6a0e60800006008cc00a90008940085500e6a0e60800006008cc0000100006008cc018540085500e6a0e60800006008cc0002500e6a,
  0xc6080000600025000060088c0006c00006000710108a0088c00001000060088c00001000060006c00e6a0e608000060088c00a500006000080008940085500e6a0e60800006008cc0000100006008cc,
  0x124a1442812428000060002000c8c0188c0088c00850000060010000100000060010000006000400002000c8c0188c0088c0002000c8c0188c0088c000600006000060018540085500e6a00c6a0e608,
  0x14ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00670016ca0088c0002000c8c0188c0088c0124a1242800006000250088c0144a,
  0x4ac010ac000ac00000014ac004ac010ac000ac0047000894008550170a000ac000250124a1242800006000ac00025008550144a1442800006000ac00894008550170a00000004ac010ac000ac,
  0x124a144281242800052000060002000ccc018cc008cc0000600a50000ac000250124a1242800006000ac00025008550144a1442800006000ac00000004ac010ac000ac00000014ac004ac010ac000ac,
  0x51000060005100006002500002000ccc018cc008cc0124a1242800052000060002000ccc018cc008cc008550144a14428000520000600894008550170a008cc000060000100006008cc008550144a,
  0xec00000014ec004ec000ec00000014ec004ec000ec006b000025000ec00000014ec000ec00000014ec004ec000ec00000014ec004ec000ec00000014ec004ec000ec004b00124a124280005200006,
  0xb000006000010000600cec008ec00025008ec00025008ec016840108b0142a000070000600cec008ec008b00000100006000ec008550000600000014ec000ec00894008550000600000014ec004ec,
  0x60000100006000060185400111008550144a144280005200006000a000894008550000600894008550000600894008550000600894008550000600ab0000a0000a0000a0000a0000a0000a0000a0,
  0x124280005200006000510000600051000060185400006008550144a0124a14428124280005200006000400185400006008550144a0124a14428124280005200006001000010000006001000000600100,
  0x14ec004ec010ec000ec00000004ec010ec000ec0069000025000ec00000014ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec00490001110124a,
  0x600025008ec0000600a900002500cec008ec00025008ec00025008ec0002500cec008ec0089001854008550000600000014ec000ec016840142a00112000070000600000014ec004ec010ec000ec,
  0x6016840142a001120000700006008550144a1442800052000060010000100000060010000006008540150a000060002500006000800008000cec008ec000060002001cec008ec0000600025008ec,
  0x88c0144a0124a1442812428000060002000c8c0188c0088c00a5000060000400185400006008550144a14428000520000600040016840142a001120000700006008550144a0124a144281242800052,
  0x601084000070000600290010840142a00007000060108400007000060108400007000060108400c0a00007000060108400a0a0000700006010840000700006000900108a00006001110088c00025,
  0x4ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac004900108400007000060108400007000060108400c0a00007000060108400a0a00007,
  0xac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00690000250124a1242800006000ac0107400075008550144a1442800006000ac,
  0x85500c6a0c60800006008ac0185400855016ca00e6a0e60800006008ac018540085500e6a00c6a0e6080c60800006008ac00890000250124a1242800006000ac0107400075008550144a1442800006,
  0x124a12428000060002000c8c0188c0088c0144a1442800006001000010000006001000000600025000060088c0006c0000600080008940106c000750085500e6a00c6a0e6080c60800006008ac01854,
  0x148c0008c000000148c0048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c004700144a0124a144281242800006000400002000c8c0188c0088c,
  0x600052000060025000855016ca008ac00025008ac00855016ca0002000cac018ac008ac008500009400075008550170a008ac00025008ac0002000cac018ac008ac00a500008c000000148c0008c,
  0x48c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c006700004000040016840142a001120005200007000060185400006000520000601854,
  0x11200007000060002500025000250004500290000250000600025017440170a010ea016ca010ca010aa0142a0080a0011200007000060002500025000250004500090000000148c0048c0108c0008c,
  0x10ac000ac0069000000014ac000ac00000014ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004900002501504010ea016ca010ca010aa0148b0142a0080a,
  0x10000600cac008ac00025008ac008540170a016ca008ac000010000600cac008ac0089000000014ac000ac00000014ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000004ac,
  0x148c0008c000000148c0008c0008000094000750085500006000940007500855000060009400075008550000600094000750085500006000940007500855000060009400075008550000600a90,
  0x2000040000400006000094008550170a0008c
]
private def s1 : State := State.mk 4 7581491135160768271814506874642713417044218 14717895177522160409658914104172054268915461 4471332517805943632883 12635148 44042931638 50312437174 2658636989623389131043 292733975779082268 16334882840200831162114884963785179663364 83441912337585486388456585334620928 18253611083 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 11, 2)]
private def w1 : List Nat := [
  0x48c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00670000060007100025000750e6090e209000f6000060005100c2a0c2080000600031,
  0x8ac0008c00006018ac008b500025018ac008ac0002000cac018ac008ac00a50016840144b0000700006008ac01684000070000600025018ac008ac0002000cac018ac008ac008500008c008550170a,
  0x470016840146b0142b0000700006008550170a0008c0168400007000060008c00025000060008c000060008c00040016840000700006018ac008ac00120018ac008ac016840146b0142b0000700006,
  0x7000060168400c0a000070000600002000060009000006001110000600025000060085500e2a00006000310008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c,
  0x4ac010ac000ac00690016840000700006016840102a00007000060168400007000060168400c0a0000700006000020000600290016840000700006016840000700006016840102a000070000601684,
  0x6008ac000250146a0126a00006008ac0002000cac018ac008ac0002000cac018ac0089000045000ac00120000ac0002500855010aa00000004ac010ac000ac00000004ac010ac000ac00000014ac,
  0x2500006008550000600080000250126a00e6a00006008ac0012000006008ac0002000cac018ac000250146a0126a00006008ac0002000cac018ac008ac0002000cac018ac00a90000010126a00e6a,
  0x14000006008ac0085500006018ac008ac00a50000060005100006000510008c0002500006000060008c01684144290000700006008550142a000060002500006008550122a00006001000010000006,
  0x168400007000060168400007000060168400007000060168400a0a00007000060009000006000520000600250016840000700006018ac008ac00850016840000700006018ac008ac00120018ac008ac,
  0x600006000ec0000200006000ec008550000600000014ec004ec010ec000ec00000014ec004ec010ec000ec006900168400007000060168400007000060168400a0a0000700006002900000200006,
  0x600080008540150a00006018ec008ec00025018ec008ec0002000cec018ec008ec00a90008540150a00006018ec00025018ec008ec0002000cec018ec008ec008900168400152000070000600140,
  0x18ac008ac00025018ac008ac00a500124a00006016840000700006008550170a0104a000060004000040008b40085500006008540122a00006000940008c00855000060085400e2a000060003100052,
  0x7000060168400007000060168400a0a000070000600090000520000600250016840000700006018ac008ac00025018ac008ac00850016840000700006018ac008ac0014000006008ac0085500006,
  0xec008550170a00000004ec010ec000ec00000014ec004ec010ec000ec00690016840124a00007000060168400007000060168400a0a0000700006002900000200006016840124a000070000601684,
  0x18ec008ec00025018ec008ec0002000cec018ec008ec00a9001094000950085500006018ec00025018ec008ec0002000cec018ec008ec008900168400152000070000600000014ec000ec0000100006,
  0x168400007000060168400a0a0000700006002900000200006016840124a00007000060168400007000060168400007000060168400a0a0000700006000900005200006000800014000006008ec00006,
  0xec008550000600000004ec010ec000ec00000014ec004ec010ec000ec0069000000014ec000ec00025000ec00000004ec010ec000ec00000014ec004ec010ec000ec00490016840124a0000700006,
  0x60002000cac018ac008ac00a5000006000400004000080008540150a00006018ec0000100006018ec008ec0002000cec018ec008ec008900168400152000070000600000014ec000ec0000100006,
  0x600051016840000700006018ac008ac0002000cac018ac008ac00850016840000700006018ac008ac00120018ac008ac008550170a0104a000060000100006008ac0085500006018ac008ac0124a,
  0xc0a00007000060168400c0a00007000060168400c0a00007000060168400c0a00007000060168400c0a00a0a0000700006000900005200006002500124a00006016840000700006008550170a0104a,
  0x4ec010ec000ec00000014ec004ec010ec000ec00690016840124a00c0a00007000060168400c0a00007000060168400c0a00007000060168400c0a00a0a0000700006002900000200006016840124a,
  0x18ec00025018ec008ec0002000cec018ec008ec0002000cec018ec008ec008900168400c0a00152000070000600000014ec000ec0000100006000ec008550170a00000014ec004ec010ec000ec00000,
  0x7000060168400a0a0000700006000900005200006000800000100006008ec00006018ec008ec00025018ec008ec0002000cec018ec008ec0002000cec018ec008ec00a9001094000950085500006,
  0xec00690016840124a00007000060168400007000060168400c0a00007000060168400a0a0000700006002900000200006016840124a00007000060168400007000060168400007000060168400c0a,
  0x18ec008ec0002000cec018ec008ec008900168400152000070000600000014ec000ec0000100006000ec008550000600000014ec004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec,
  0x60004000040000800000100006008ec00006018ec008ec008540150a00006018ec008ec00025018ec008ec0002000cec018ec008ec00a90008540150a00006018ec00025018ec008ec0002000cec,
  0x6000710088c016840126a00007000060188c0088c0002001c8c0188c0088c0002001c8c00c8c0188c0088c0085000e6a0000600071000060006000040016840000700006008550170a0124a0104a,
  0x4ac010ac000ac00470016c4016aa0168a000070000601854008550126a000060000100006000ac00006000ac0000600000014ac004ac010ac000ac00000014ac004ac010ac000ac006700000600051,
  0x600060000730000700006000730000600073000060027000060016c4016aa0168a0017200072000070000600073000060027000070000ac0126a00006000010000600006000ac0000600000014ac,
  0x14ac000ac0000600000014ac004ac010ac000ac00000014ac004ac010ac000ac006700124a00006016840000700006008550104a106480000600051000060006000060016c4016aa0168a0017200007,
  0x6000010000600250000ac0126a126480000600000014ac000ac0000600000014ac004ac010ac000ac00470008540174a0170a016ca016aa0168a000070000601854008550126a126480000600000,
  0x4001854008550144a0124a00006016840144b0000700006008550104a106480000601854008550144a0000600060000400000100006018cc008cc00052000060005300006000530000600a5000001,
  0x70000ac00000014ac004ac010ac000ac00470008540170a016ca016aa0168a0146a000070000601854008550170a00000014ac004ac010ac000ac00000014ac004ac010ac000ac006700126a00006,
  0x170a016ca016aa0168a0146a00172000070000600060000730000700006000730000600073000060027000060008540174a0170a016ca016aa0168a0146a00172000720000700006000730000600270,
  0x60188c0088c01894008950146a000060188c0088c01854008550170a0146a0126a000060188c0088c0002001c8c0188c0088c0002001c8c00c8c0188c0088c00a500006000060000600085405c2c,
  0x16840000700006008550170a000ac016840000700006000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00670016840000700006000ac00000014ac004ac010ac000ac004700126a,
  0x60008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00670000000048c0108c0008c000000148c0048c0108c0008c004700146a0126a000060004000060,
  0x108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00670000000048c0108c0008c000000148c0048c0108c0008c004700146a0126a00e6a00006000600006000060008540170a,
  0x104a0000601074008550170a0144a0104a0000601074008550170a0188c0088c0144a0124a000060002000c8c0188c0088c00a500000600060000600006000060008540170a000060008c000000048c,
  0x10cc000cc00000014cc004cc010cc000cc0047000006002500088c001400188c0088c008550170a0124a0104a000060002000c8c0188c0088c008500168400007000060188c0088c008550170a0124a,
  0x170a0124a0104a0005200006000cc008540170a0144a0104a0005200006000cc0085400006008550144a0124a0005200006000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000004cc,
  0x8550170a00000014cc004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc006700168400a0a00152000070000600855,
  0x16ca0168a00a0a00007000060104400a0a106491024900152000520000700006000cc0085500006008540170a0144a0104a0005200006000cc014440124a00a0a1464914249000520000700006000cc,
  0x6000400004001074008550170a0144a0124a0104a000060004000040008540170a0144a0104a0005200006016840144a001120000700006008550144a0124a000520000600060008540174a0170a,
  0x6008ac0002000cac018ac008ac0002000cac018ac008ac00025008ac0002000cac018ac008ac00a500008c000000048c0108c0008c000000148c0048c0108c0008c00630000060003100e2a0e208,
  0x8550007200032000060003300006000330000600030016ca008ac016840000700006008ac0002000cac018ac008ac00025008ac016ca0002000cac018ac008ac0085000025008ac00025000060008c,
  0x700006008cc000060002000ccc018cc008cc00850000320000600030002300168400007000060008c0004000020008b40085500006000720003200006008b40085500006000320000600230008b4,
  0x4ec010ec000ec00000014ec004ec010ec000ec00470008cc0002000ccc018cc008cc00a50008d40085500006008cc0168400c0a001520000700006008cc000060002000ccc018cc008cc01684,
  0x4ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00670001530000700006000ec0012000006000f5000ec0000600025000ec00000004ec010ec000ec00000004ec010ec000ec,
  0x50c0110c0010c000000050c0110c000000050c0110c0010c0049000025000060002500025016840080a000070000600025002900170a000ec00025000ec0170a00000004ec010ec000ec00000,
  0x1684000070000600074008550146a0126a0000600d0c0090c00890000250010c000000050c0110c0010c000000050c0110c000000050c0110c0010c00690000250010c001200010c00006000250010c,
  0x6000800000600d0c0090c0007200006000800000600d0c0090c000720000600a90000800008000080000800008000080000060009000074008550000600074008550146a0126a0000600d0c0090c,
  0x8cc000060002000ccc018cc008cc0002000ccc018cc008cc000600008000074008550126a0144a0015200072000060090c000720000600120000060090c0007200006000800000600d0c0090c00072,
  0xec00000014ec004ec010ec000ec0049000025000060002500025000250000600025002900168400c0a0080a00152000070000600025000060002500025000250004500090008cc0012000006008d5,
  0x4ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0069000025000060000600120000ec0000600025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec,
  0xc0a001520000700006000010126a00c6a0c6080000600cec008ec016840000700006008ec00006000010126a00c6a0c6080000600cec008ec0089000025000ec0170a00000004ec010ec000ec00000,
  0x70000600156000320000600040000800012000006008ec00006000800000600cec008ec00006000800000600cec008ec000060000100006008ec00006000800000600cec008ec0000600a9001684,
  0x10cc000cc0047000074008550170a000cc0000100006000d500006000cc00074008550170a00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00670016840146b00152,
  0x700006008ec0002000cec018ec008ec00854008ec00855016ca0002000cec018ec008ec00850000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc,
  0x100006000d500006000cc0004000025008ec001330000700006008ec0002000cec018ec008ec0002000cec018ec008ec00045008ec0002000cec018ec008ec00a50008f400855016ca008ec00153,
  0x4ec010ec000ec00000004ec010ec00000004ec010ec000ec00000014ec004ec010ec000ec00470008cc016ca0002000ccc018cc008cc0085000032000060006001684001520000700006000cc,
  0x146b0144b0000700006000ec008550170a00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec006700168400c8b0000700006000ec00120000f5000ec0000600025000ec,
  0x470008cc0002000ccc018cc008cc00a50008d400855016ca00006008cc00140008cc000060002000ccc018cc008cc00060008540170a00006000ec00140000ec008d50085500006016840108b00c8b,
  0x14ec004ec010ec000ec00670016840000700006000ec00120000f5000ec0000600045000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec,
  0x8d5008cc000060002000ccc018cc008cc0002000ccc018cc008cc0006000074008550170a00006000ec00140000ec0000600025000ec0170a00000004ec010ec000ec00000004ec010ec000ec00000,
  0x8550170a00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00670016840c6090000700006000d60002000040016840000700006008cc00120,
  0x4ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00470016840146b0000700006008550170a000ac016840000700006000ac0000100006000b5000ac00006000ac00025000ac,
  0xccc018cc008cc0085000025008cc0000100006008d500006008cc0002000ccc018cc008cc0002000ccc018cc008cc00045008cc0002000ccc018cc008cc00a50000ac00000004ac010ac000ac00000,
  0x8d400855000720003200006008d4008550174a000720003200006008d4008550174a000320000600030008cc01684001520000700006008cc0002000ccc018cc008cc016840000700006008cc00020,
  0x320000600030000600002001684000720003200007000060003300006016840108b104290000700006000b5008550174a00152000320000600030000ac0000100006000b500006000ac0004000020,
  0x74008550170a000cc0000100006000d500006000cc00074008550170a00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00670016840146b00152000070000600156,
  0x2000cec018ec008ec00854008ec00855016ca0002000cec018ec008ec00850000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00470,
  0x6000cc0004000025008ec001330000700006008ec0002000cec018ec008ec0002000cec018ec008ec00045008ec0002000cec018ec008ec00a50008f400855016ca008ec001530000700006008ec,
  0x174a0170a0168a00c0a00a0a00007000060174a00072008540174a0170a016aa00c0a0080a00007000060174a00072000700007200032000060006001684001520000700006000cc0000100006000d5,
  0x8540174a0170a016aa0168a00c0a00007000060174a00072008540174a016aa0168a0102a00c0a00007000060174a00072008540174a0170a016aa0168a00e0a00c0a00007000060174a0007200854,
  0x174a0170a016ca0168a00a0a000070000600072008540174a0170a016ca016aa0080a00007000060007200070000720003200006000600085405c2c0174a0170a016ca016aa0168a00c0a0000700006,
  0x168a0000700006008540174a0170a016ca016aa0168a000070000600072008540174a016ca016aa0168a0102a000070000600072008540174a0170a016ca016aa0168a00e0a00007000060007200854,
  0x25008ac00855016ca0002000cac018ac008ac008500008c0170a000000048c0108c0008c000000148c0048c0108c0008c006300122a000060002000020000600085405c2c0174a0170a016ca016aa,
  0x250007200032000060003300006000330000600030008ac0002000cac018ac008ac00a50016840108b0144b000070000600855016ca008ac016840108b0000700006008ac0002000cac018ac008ac,
  0x74008550146a0000600072000320000600033000060003300006000300000600025000060008c0000600071008ac0002000cac018ac008ac000200002500072000320000600025000320000600230,
  0x8c0004000025008ac0002000cac018ac008ac00060000600006001854008550146a00c6a0c6080000600020001400108c000950085500c6a0c6080000600072000320000600045000320000600230,
  0x10840c6090000700006000d5000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc004700170a00032000060003000230016840000700006,
  0xcec018ec008ec0085000025000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc006700168400c0a001520000700006000cc00025000cc,
  0x80a00007000060002500290008ec0002000cec018ec008ec00a50008540174a0170a016aa0168a00c0a00007000060007400855000060002000cec018ec008ec0000200006008ec008550000600020,
  0x50c0110c000000050c0110c0010c00690000250010c000250010c0002500006000060010c000000050c0110c0010c000000050c0110c000000050c0110c0010c0049000025000250002501684,
  0x8000080000800008000080000060009000074008550000600074008550146a0000600d0c0090c01684000070000600074008550146a0000600d0c0090c00890000250010c000000050c0110c0010c,
  0x15200072000060090c0007200006000800000600d0c0090c00072000060011300072000060090c0007200006000800000600d0c0090c0007200006000800000600d0c0090c000720000600a9000080,
  0x6000250000600025000060015300007000060085500006000250000600250008ec0002000cec018ec008ec010840c6090000700006008f5008ec0002000cec018ec008ec0008000074008550144a,
  0xc8b0146b001520000700006008cc00855016ca0002000ccc018cc008cc00850016840104b0000700006001160003200006000600004000040017440170a016aa0168a00c0a00172000070000600025,
  0x4ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00470008cc0002000ccc018cc008cc00a5000854016ca00006008cc0007400855000060002000ccc018cc008cc01684,
  0x25000ec001130000700006000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00670001530000700006000ec00025000ec00025000ec00000004ec010ec000ec,
  0x50c0110c0010c00690000250010c000250010c0011300007000060010c000000050c0110c0010c000000050c0110c000000050c0110c0010c0049000025000250000600025000250002500290000ec,
  0x8550000600074008550146a0000600d0c0090c1464300152000070000600855016ca00074008550146a0000600d0c0090c00890000250010c0011300007000060010c000000050c0110c0010c00000,
  0x90c00006000800000600d0c0090c000060007300007000060090c00006000800000600d0c0090c00006000800000600d0c0090c0000600a90000800008000080000800008000080000060009000074,
  0xec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00470008cc0002000ccc018cc008cc016840000700006008cc0002000ccc018cc008cc00060000800002500006,
  0x25000ec001130000700006000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0067001684001520000700006000ec00025000ec00025000ec00000004ec010ec,
  0x16ca0002000ccc018cc008cc008500170a0003200006000400006000040017440170a016ca016aa0168a0017200007000060002500006000250000600025000060002500006000250000600250000ec,
  0xec00000014ec004ec010ec000ec00470008cc0002000ccc018cc008cc00a5000854016ca00006008cc0007400855000060002000ccc018cc008cc0168400c8b0146b0144b0000700006008cc00855,
  0x10ec000ec00000014ec004ec010ec000ec00670016840000700006000ec00025000ec010840146b0144b0000700006000f5000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec,
  0x8cc0002000ccc018cc008cc010840146b0144b0000700006008d5008cc0002000ccc018cc008cc00060000740085500006000ec00074008550000600025000ec00000004ec010ec000ec00000004ec,
  0x8550174a000720000200006008550174a0007200070000720003200006016840146b001520000700006008550170a000320000600030016840c6090000700006000d60002000040016840000700006,
  0x6008550170a000720003200006000600085405c2c0174a0170a016aa0168a00007000060000200006008550174a000720000200006008550174a000720000200006008550174a000720000200006,
  0x70000600855016ca008ac016840000700006008ac0002000cac018ac008ac00025008ac00855016ca0002000cac018ac008ac00850016840104b00007000060011600020016840146b0144b00007,
  0x25000cc00025000cc00025000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00470008ac0002000cac018ac008ac00a50016840144b,
  0x600025000250000600025000250002500090000ec00025000ec001130000700006000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00670000320000600030,
  0x10c000000050c0110c0010c000000050c0110c0010c00690000250010c000250010c0011300007000060010c000000050c0110c0010c000000050c0110c000000050c0110c0010c004900007400855,
  0x800008000080000060029000074008550000600074008550146a0000600d0c0090c1464300152000070000600855016ca00074008550146a0000600d0c0090c00890000250010c001130000700006,
  0x720003200006000600008000073000060090c00006000800000600d0c0090c000060007300007000060090c00006000800000600d0c0090c00006000800000600d0c0090c0000600a900008000080,
  0x4cc010cc000cc00000014cc004cc010cc000cc00470008ac0002000cac018ac008ac016840000700006008ac0002000cac018ac008ac0002000074008550146a000720003200006000600085500c0a,
  0x10ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00670000320000600030016840000700006000cc00025000cc00025000cc00000004cc010cc000cc00000004cc010cc000cc00000,
  0x600007200032000060006000040017440170a016ca016aa0168a001720000700006000250000600025000060002500006000250000600250000ec00025000ec001130000700006000ec00000004ec,
  0x88c0002000c8c0188c0088c0002000c8c0188c0088c000250088c00855016ca0002000c8c0188c0088c0085001684144290000700006001560142a0000600020000400002000073000320000700006,
  0x10ac000ac0067000025000ac000b400006000ac000250000600006000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0047000855016ca,
  0x108b0104b0000700006000ac000b4000ac00006000ac00113000070000600000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac,
  0xac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac006700088c0002000c8c0188c0088c00a500006001704016ca016aa0168a0108b0104b000070000601684,
  0x10ac000ac00000014ac004ac010ac000ac0047000074008550170a000ac016840000700006000ac0000100006000b5000ac00006000ac00074008550170a00000004ac010ac000ac00000004ac010ac,
  0x16ca016aa0168a0000700006000530000600053000060005300006000530000600250000ac0000100006000b500006000ac00045000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac,
  0x148c0048c0108c0008c006300122a000060003100006000400002000c8c0188c0088c000010000600895000060088c00074008550170a0088c0002000c8c0188c0088c0006000040017440170a,
  0x600855016840108b0146b001520000700006008551042900116016840c6090000700006000d6000320000600030002300168400007000060008c000000048c0108c0008c000000048c0108c0008c,
  0x700006008cc00025008cc016840108b00c8b000d200007000060002000ccc018cc008cc0085010429000750c609000d6016840146b001520000700006001560003200006016840146b0015200007,
  0x168a0108b00c8b000070000600053000060168400c8b000070000600053000060005300006002500002000ccc018cc008cc00a50016840108b00c8b000d20000700006008cc016840108b00c8b00152,
  0x10429000750c609000d6016840146b0144b00007000060015600032000060085410429008550004000025008cc0002000ccc018cc008cc0002000ccc018cc008cc00025008cc00040016c4010cb016aa,
  0x53000060005300006002500002000ccc018cc008cc00a50016840108b00c8b000d20000700006008cc00140008cc00025008cc016840108b00c8b000d200007000060002000ccc018cc008cc00850,
  0x40016840108b00c8b0000700006008cc0002000ccc018cc008cc0002000ccc018cc008cc00025008cc00040016c4010cb016aa0168a0108b00c8b000070000600053000060168400c8b0000700006,
  0x720003200006016840015200007000060146b001520003200006000300015600854104290085512429001360002510429000750e609000f6016840c6090000700006000d600020008541042900855,
  0xccc018cc008cc0085010429000750c609000d6016840146b0015200007000060015600032000060003000854104290085500020016840146b0144b0007200032000070000601684000070000600152,
  0x60005300006002500002000ccc018cc008cc00a50016840108b00c8b000d20000700006008cc016840108b00c8b001520000700006008cc00025008cc016840108b00c8b000d2000070000600020,
  0x32000060085410429008550004000025008cc0002000ccc018cc008cc0002000ccc018cc008cc00025008cc00040016c4010cb016aa0168a0108b00c8b000070000600053000060168400c8b00007,
  0x174a0170a016aa0168a00e0a00c0a00007000060174a00072008540174a0170a0168a00c0a00a0a00007000060174a00072008540174a0170a016aa00c0a0080a00007000060174a000720007000072,
  0x600060008540174a0170a016ca016aa0168a00c0a0000700006008540174a0170a016aa0168a00c0a00007000060174a00072008540174a016aa0168a0102a00c0a00007000060174a0007200854,
  0x72008540174a0170a016ca016aa0168a00e0a000070000600072008540174a0170a016ca0168a00a0a000070000600072008540174a0170a016ca016aa0080a000070000600072000700007200032,
  0x1560142a000060002000020000600085405c2c0174a0170a016ca016aa0168a0000700006008540174a0170a016ca016aa0168a000070000600072008540174a016ca016aa0168a0102a0000700006,
  0x60008c00074008550170a000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c0067001684144290000700006,
  0x8ac008500008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c0047000074008550170a0008c0168400007000060008c00025000060008c,
  0x450004500045000250126a00e6a0e6080000600090008ac0002000cac018ac008ac00a50008b400855016ca008ac0002000cac018ac008ac00045008ac00854008ac00855016ca0002000cac018ac,
  0x1000060126a0144a00006000cc00000004cc010cc000cc00000004cc010cc00000004cc010cc000cc004900004500045000450004500045000250126a00e6a0e6080000600290000450004500045,
  0x8cc00890016840124a0000700006000cc00001000060126a0144a00006000cc00074008550170a00000004cc010cc000cc00000004cc010cc00000004cc010cc000cc00690000250124a00006000cc,
  0x800006000ccc008cc0000600060008cc00006000800000600ccc0000600060008cc000060006000ccc008cc0000600a900006000ccc008cc000250126a00006008cc0085400855016ca0006000ccc,
  0x8ac0085410429008ac00855016ca0002000cac018ac008ac008500008c0002500006000060008c000400002000cac018ac008ac0000100006008ac00006008ac0002000cac018ac008ac00045008ac,
  0x40017440170a016ca016aa0168a0000700006000530000600053000060005300006000530000600250008ac0002000cac018ac008ac00a50008b400855016ca008ac0002000cac018ac008ac00045,
  0x740ec090c609000750e609000f601684144290000700006001560142a0122a0000600060000400002000cac018ac008ac000010000600006008ac00006008ac0002000cac018ac008ac00045008ac,
  0x7000060008c000250008c001130000700006000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c0067000116,
  0x2500006000060008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00470016840108b0142a0011200007000060008c016840108b0104b,
  0x4ac010ac000ac00490000250011300007000060002500025000250004500290016840108b0104b0080a00007000060002500113000070000600025000250002500045000900008c000250008c,
  0x113000070000600000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac0069000025000ac000250c609000060185500006000ac00000004ac010ac000ac00000004ac010ac000ac,
  0x6008ac00006000800000600cac008ac0000600a900004500cac00025008ac00025008ac016ca0185400e6a00c6a104690c6080000600cac008ac00890016840108b0104b000070000600025000ac,
  0x740085500060000800008000cac00006000800000600cac008ac0000601704010ea010ca010aa00e6a00c6a0104a0c60800006008ac000060000100006008ac0000600001000060185500e6a10469,
  0x20
]
private def s2 : State := State.mk 4 7581491135809805417816984248908249662312698 14717895177522318865993389671655989862379269 3286128296259250762739 12635148 44044991926 50310372790 2363489084444036304931 292733975779082268 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5)]
private def w2 : List Nat := [
  0x16ca016aa0088c0002000c8c0188c0088c0002000c8c0188c0088c008500000600051000060005100006000510006c000000046c0106c0006c000000146c0046c0106c0006c004300142a0122a00006,
  0x8550170a000ac00025000ac00025000ac008940106c00075008550170a00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00670,
  0x16aa0168a0142a000070000600000014cc004cc010cc000cc00630000ac00025000ac00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0047000894,
  0x168a0142a00a0a0017200072000320000700006000330000600033000060023000020008540174a0170a016ca016aa0168a0142a0017200032000070000600033000060023000030008540170a016ca,
  0x11100a6a0a6080000600025000060006c00006000710088c0002000c8c0188c0088c00a5000060000200085405c2c0170a016ca016aa0168a0142a00172000070000600020008540174a0170a016ca,
  0xa0a000070000601084000070000600290010840142a00007000060108400007000060108400e0a00007000060108400c0a00007000060108400a0a0000700006010840000700006000900108a00006,
  0x4ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac004900108400007000060108400e0a00007000060108400c0a000070000601084,
  0x2001cac008ac0089000025000ac00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0069000025000ac00025000ac,
  0x400002000c8c0188c0088c0002000c8c0188c0088c000600006000060001000010000006001000000600025000060006c00006000800000100006008ac000010000600cac008ac0000100006008ac,
  0x14ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00670016ca016aa0088c0002000c8c0188c0088c00025016ca0088c00850001110124a12428000060005100006,
  0x10ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0047000894008550170a000ac00025000ac00000014ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000,
  0x400002000ccc018cc008cc00052000060005300006000530000600a5000025000520000600025000520000600250000ac00025000ac00000014ac000ac00000014ac004ac010ac000ac00000004ac,
  0xac0067000025000ac00025000ac00000014ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac004700088c00a5000060,
  0x60000250170a000ac00025000ac00000014ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac,
  0x16ca016aa0168a0108a00c0a000070000601704016ca016aa0168a0108a00a0a000070000601704016ca016aa0168a0108a00007000060009000006000400002000c8c0188c0088c0002001c8c0088c,
  0x16ca016aa0168a0108a00007000060029001704016ca016aa0168a0108a0142a000070000601704016ca016aa0168a0108a0122a000070000601704016ca016aa0168a0108a00e0a000070000601704,
  0x16ca016aa0168a0108a0122a000070000601704016ca016aa0168a0108a00e0a000070000601704016ca016aa0168a0108a00c0a000070000601704016ca016aa0168a0108a00a0a000070000601704,
  0x148c0048c0108c0008c00690000250008c000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c0049001704,
  0x60088c000010000600c8c0088c00001000060088c00001000060088c00890000250008c000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c,
  0x5300006000250005200006002500088c00a500185400855016ca016aa0088c00025016ca0088c00850001110144a1442800006001000010000006001000000600025000060006c000060008000001,
  0x16aa0168a0142a0000700006000cc00000014cc000cc00001000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0047000006,
  0xcc00001000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00670008540174a0170a016ca,
  0x16ca016aa0168a0108a0142a00007000060009000006000400002000c8c0188c0088c0002001c8c0088c000400006001704016ca010cb016aa0168a0108b0106a0142a0000700006000cc00000014cc,
  0x108a0142a000070000601704016ca016aa0168a0108a0142a00e0a000070000601704016ca016aa0168a0108a0142a00c0a000070000601704016ca016aa0168a0108a0142a00a0a000070000601704,
  0x70000601704016ca016aa0168a0108a0142a00a0a000070000601704016ca016aa0168a0108a0142a00007000060029001704016ca016aa0168a0108a0142a000070000601704016ca016aa0168a,
  0x108c0008c000000148c0048c0108c0008c0049001704016ca016aa0168a0108a0142a000070000601704016ca016aa0168a0108a0142a00e0a000070000601704016ca016aa0168a0108a0142a00c0a,
  0x48c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00690000000148c0008c000250008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c,
  0x1000000600100000060002500006000060008000001000060088c000010000600c8c0088c00001000060088c00001000060088c00890000000148c0008c000250008c000000148c0048c0108c0008c,
  0x250170a0005200006002500088c0002000c8c0188c0088c000250088c00a500002500855016ca016aa0088c0002000c8c0188c0088c00025016ca0088c008500144a0124a14428124280000600100,
  0x2500052000060005300006002500088c000250088c00a500002500855016ca016aa0088c00025016aa0088c008500144a0124a1442812428000060004000040000400002500052000060005300006,
  0x188c0088c0124a12428000060002000c8c0188c0088c0144a0124a14428124280000600025016ca0088c0144a0124a1442812428000060002000c8c0188c0088c008500000600040000400004000040,
  0x106c00075008550170a00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00670016ca016aa0088c0002000c8c,
  0x10ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac0047000894008550170a000ac000250124a1242800006000ac00001008550144a1442800006000ac00894,
  0x8540170a016ca016aa0168a0142a000070000600000014cc004cc010cc000cc0063000006000510000600051000ac000250124a1242800006000ac00001008550144a1442800006000ac00000004ac,
  0x174a0170a016ca0168a0142a00a0a0017200072000320000700006000330000600033000060023000020008540174a0170a016ca016aa0168a0142a0017200032000070000600033000060023000030,
  0xa5000060000400004000025008550144a0124a1442812428000060004000025008550144a0124a144281242800006000200085405c2c0170a016ca016aa0168a0142a0017200007000060002000854,
  0x10ac000ac0047000006001110000600051000060005100006001110088c0002000c8c0188c0088c0144a0124a144281242800006000250088c0144a0124a1442812428000060002000c8c0188c0088c,
  0xac00670000450170a000ac000250124a1242800006000ac000010144a1442800006000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac,
  0x45000060005300006000450000600250000060011100000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac,
  0x40000250144a0124a14428124280000600100001000000600060000450170a000ac000250124a1242800006000ac000010144a1442800006000ac00100010740007500006000ac0006c0000600040,
  0x400002000c8c0188c0088c0124a12428000060002000c8c0188c0088c0144a1442800006001000010000006001000000600025000060006c000060004000040000250144a0124a144281242800006,
  0x10ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac004700088c016ca0085000006000510000600051017440170a016ca016aa0168a144290000700006001560006c000400004000040,
  0xac00000004ac010ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000045000ac00025000ac00025000ac00000004ac010ac000ac00000004ac,
  0xac0047000855016ca016aa0088c0002000c8c0188c0088c0002000c8c0188c0088c0006000074008550170a000ac0168400c8b0000700006000ac00025000ac00074008550170a00000004ac010ac,
  0xac00000014ac004ac010ac000ac0067000025000ac00025000ac000250000600006000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac,
  0x108b0104b0000700006016840108b0104b0000700006000ac00025000ac00113000070000600000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac,
  0x250000ac00025000ac00045000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac004700088c00a500006001704016ca016aa0168a,
  0x10ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000040017440170a016ca016aa0168a0000700006000530000600053000060005300006,
  0x700006016840142a00c0a0000700006016840142a00a0a00007000060009000006000710170a000ac016840000700006000ac00025000ac00025000ac0170a00000004ac010ac000ac00000004ac,
  0x6016840142a00e0a0000700006016840142a00c0a0000700006016840142a00a0a000070000600290016840142a0000700006016840142a0000700006016840142a0000700006016840142a00e0a,
  0x4cc010cc000cc00690016840000700006000cc00025000cc00025000cc00000004cc010cc000cc00000004cc010cc00000014cc004cc010cc000cc00490016840142a0000700006016840142a00007,
  0x2000ccc018cc008cc0002000ccc018cc008cc0007400855016ca0007400855016aa00890016840000700006000cc00025000cc00025000cc00000004cc010cc000cc00000004cc010cc00000014cc,
  0x6000740085500a6a0a60800006000250000600006000710170a0088c0002000c8c0188c0088c000600006000060000600007400855000b400075000b600006000740085500a6a0a6080000600080,
  0x2000c8c0188c0088c0124a12428000060007400855016aa008500170a0104a000060005100006000400002000c8c0188c0088c0002000c8c0188c0088c000600006000060000740085500c6a0c608,
  0x6000cc00000014cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0047000006002500088c00a5000854016ca016aa0088c,
  0x14cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc006700005300006000cc000250144a00052,
  0x6014ec010ec00000004ec010ec00000004ec010ec00000004ec010ec00000004ec010ec005500005200006000530000600051000cc000530000700006000cc000250144a0005200006000cc00000,
  0x600cec008ec0095000025010ec016840108b00c0a0000700006014ec010ec00000004ec010ec00000004ec010ec00000004ec010ec00000004ec010ec0075000025010ec016840108b00c0a00007,
  0x60000100006008ec00006001400000600cec008ec0000600b5000140001400014000140000060014000140001400015000006000010000600cec008ec0007400855000060007400855016aa00001,
  0x2000c8c0188c0088c0144a0000600040008540174a0170a016ca016aa0168a000070000600053000060006000140001200000600cec008ec000060000100006008ec00006001400000600cec008ec,
  0x5300006000530000600a50016a40168a00a8b0142a00052000070000600053000060005300006002500088c016aa008500144a0124a1242800006000400002000c8c0188c0088c0124a1242800006,
  0x12428000060004000040000250170a0088c00040008540174a0170a016ca016aa0168a0142a00c0a00052000070000600053000060005300006002500088c00a500002500855016ca016aa0088c00040,
  0x16ca016aa0168a0142a00c0a0005200007000060005300006000250005200006002500088c00a5000854016ca016aa0088c0002000c8c0188c0088c0007400855016aa008500170a0144a0124a0104a,
  0x47000855016ca016aa0088c0002000c8c0188c0088c0002000c8c0188c0088c0002000c8c0188c0088c008500000600051000060004000040000400002000c8c0188c0088c00040008540174a0170a,
  0xac00000004ac010ac000ac00000014ac004ac010ac000ac0067000025000ac00025000ac000250000600006000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac,
  0x88c00a500006001704016ca016aa0168a0104b0000700006017040150b016ca016aa0168a0104b0000700006000ac00025000ac00113000070000600000004ac010ac000ac00000014ac004ac010ac,
  0x2500006000250000601704010ea016ca010ca016aa010aa0080a0011200007000060002500006000250000600045000060009000006002500170a0088c0002000c8c0188c0088c0002000c8c0188c,
  0xcc006900005300006000cc000010144a0005200006000cc000250000600006016840108b0144a0124a12428000520000700006004cc000cc00000014cc004cc000cc00000014cc004cc000cc00490,
  0x16aa00890000530000700006000cc000010144a0005200006000cc0002500006000cc00006016840108b0144a0124a12428000520000700006004cc000cc00000014cc004cc000cc00000014cc004cc,
  0x80000800000600ccc008cc00006000800000600ccc008cc00006000800000600ccc008cc000060000100006008cc0000600a9000006000800000600ccc008cc000800000600ccc008cc0007400855,
  0x855016ca0002000c8c0188c0088c008500170a0104a000060005100006000400002000c8c0188c0088c0002000c8c0188c0088c0004001704016ca016aa0168a000070000600053000060005300006,
  0x10cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc0047000006002500088c0002000c8c0188c0088c00a5000854016ca016aa0088c0002000c8c0188c0088c0124a124280000600074,
  0x14cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc006700005300006000cc000250144a0005200006000cc00000014cc000cc00000014cc004cc010cc000cc00000004cc,
  0x142a0000700006004ec00000014ec004ec000ec00490000cc000530000700006000cc000250144a0005200006000cc00000014cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000,
  0x14ec000ec00000014ec004ec000ec016840142a0000700006004ec00000014ec004ec000ec00690000530000700006000ec000250005200006000ec00000014ec000ec00000014ec004ec000ec01684,
  0x8000080000800008000080000800009000006000010000600cec008ec000010000600cec008ec0007400855016ca0007400855016aa00890000530000700006000ec000250005200006000ec00000,
  0x168a000070000600053000060006000080000800000600cec008ec00006000800000600cec008ec000060000100006008ec00006000800000600cec008ec000060002500006008ec0000600a9000080,
  0x2500088c016ca0002000c8c0188c0088c008500144a0124a1242800006000400002000c8c0188c0088c0124a12428000060002000c8c0188c0088c0144a0000600040008540174a0170a016ca016aa,
  0x60005300006002500088c0002000c8c0188c0088c00a500002500855016ca016aa0088c000400005300006000530000600a50016c4016aa0168a0142a00052000070000600053000060005300006,
  0x88c0007400855016ca0002000c8c0188c0088c008500170a0144a0124a0104a12428000060004000040000250170a0088c00040008540174a0170a016ca016aa0168a0142a00052000070000600053,
  0x188c0088c00040008540174a0170a016ca016aa0168a0142a0005200007000060005300006000250005200006002500088c0002000c8c0188c0088c00a5000854016ca016aa0088c0002000c8c0188c,
  0x5300006002500088c0002000c8c0188c0088c00a5000854016ca016aa0088c0007400855016aa0002000c8c0188c0088c008500170a0144a0124a0104a12428000060004000040000400002000c8c,
  0x200004000040000400004000040008540174a0170a016ca016aa0168a0142a00c0a0005200007000060005300006
]
private def s3 : State := State.mk 4 7581493794265955405288132357529423725023482 14717895177522160448353987370648936364551941 4490355722614776738803 12635148 45267631542 49238728118 2658636989623389131043 292733975779082780 16334882840200831162114884963785179663364 83441912337585486388456585334620928 18253611083 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 11, 2)]
private def w3 : List Nat := [
  0x10cb016aa0168a000d20000700006016a4010ab00cab0168a0000700006008cc0002000ccc018cc008cc0085010429000750c609000d6016a40168a0a6090000700006000b600032000060023000030,
  0x16aa0168a0000700006000530000600053000060025000025008cc0002000ccc018cc008cc00a50016c4010cb016aa0168a00a0a000d20000700006008cc0002000ccc018cc008cc00025008cc016c4,
  0x510003200006008541042900855000400002000ccc018cc008cc0002000ccc018cc008cc0002000ccc018cc008cc00025008cc00040016c4010cb016aa0168a00007000060005300006016c4010cb,
  0xec0067000045000ec00025000ec00045000ec00000004ec010ec000ec00000004ec010ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00470008cc016ca00850000060005100006,
  0x10ec000ec00000014ec004ec010ec000ec00470008cc0006000074008550170a000ec0168400c8b0000700006000ec00025000ec00074008550170a00000004ec010ec000ec00000014ec004ec010ec,
  0x25000ec00025000ec0170a00000004ec010ec000ec00000014ec004ec010ec000ec0067000045000ec00025000ec00045000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec,
  0x250010c000000050c0110c000000050c0110c0010c000000150c0050c0110c0010c0049000025000060002500025000f300007000060002500025000900170a000ec0168400e0a0000700006000ec,
  0x290000010000600d0c0090c0007400855016ca0007400855016aa008900168400e0a00007000060010c000250010c000250010c000000050c0110c006900168400e0a00007000060010c000250010c,
  0xd0c0090c0007200006000730000700006000740085500a6a0a60800072000060090c0007200006000740085500c6a0c60800072000060090c000720000600a90000800008000080000800008000006,
  0x110c0010c004700000600250008cc00a50008d400855016ca016aa008cc0002000ccc018cc008cc00060000800002001d0c00d0c0090c0007200006000800000600d0c0090c00072000060008000006,
  0x150c0050c0110c0010c0067000053000060010c000250144a00052000060010c000450010c000000050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c000000150c0050c,
  0x70000600090000060007100052000060005300006000510000600051000060010c0005300007000060010c000250144a00052000060010c0168400007000060010c00006000000050c0110c0010c,
  0x290016840142a0102a0000700006016840142a0102a0000700006016840142a0102a0000700006016840142a0102a00e0a0000700006016840142a0102a00c0a0000700006016840142a0102a00a0a,
  0x12c000000152c0052c0112c0012c000000052c0112c000000152c0052c0112c0012c00490016840142a0102a0000700006016840142a0102a00c0a0000700006016840142a0102a00a0a0000700006,
  0x16ca0007400855016aa00890000000152c0012c000250012c016840142a0011200007000060012c000000152c0052c0112c0012c00690000000152c0012c000250012c016840142a001120000700006,
  0x124a124280005200006000600006000060000600000100006000010000600001000060027000e6a0e60800006000740085500a6a0a60800006000800002000d2c0192c0092c000250092c0007400855,
  0x67000053000060010c000250010c00053000060010c000000050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c000000150c0050c0110c0010c0047000006000600004000025,
  0x25000900005200006000530000600053000060005100006000510170a0010c0005300007000060010c000250010c00053000060010c0170a000000050c0110c0010c000000150c0050c0110c0010c,
  0x12c000250012c000000152c0012c000000052c0112c0012c000000052c0112c000000152c0052c0112c0012c0049000025000250002500045000060029000025000060002500025000250000600025,
  0x600001000060092c0000600a90000010000600d2c0092c0007400855016ca0007400855016aa00890000000152c0012c000250012c000000152c0012c000000052c0112c0012c00690000000152c,
  0x470008cc00040008540174a0170a016ca016aa0168a0000700006000600004000080000800000600d2c0092c00006000800000600d2c0092c00006000800000600d2c0092c0000600001000060092c,
  0x10ec000ec00000014ec004ec010ec000ec0067000045000ec00025000ec00045000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec,
  0x110c0010c000000150c0050c0110c0010c0049000025000060002500025000f300007000060002500025000900170a000ec0168400e0a0000700006000ec00025000ec00025000ec0170a00000004ec,
  0x16ca0007400855016aa008900168400e0a00007000060010c000250010c000250010c000000050c0110c006900168400e0a00007000060010c000250010c000250010c000000050c0110c000000050c,
  0xa60800072000060090c0007200006000740085500c6a0c60800072000060090c000720000600a9000080000800008000080000800000600290000010000600d0c0090c000f300007000060007400855,
  0x8cc0002000ccc018cc008cc0002000ccc018cc008cc00060000800002001d0c00d0c0090c0007200006000800000600d0c0090c0007200006000800000600d0c0090c0007200006000740085500a6a,
  0x250144a0124a1242800006000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000004ec010ec00000014ec004ec010ec000ec00470008cc016aa0085000006000400002000ccc018cc,
  0x1042800006000ec00074008550170a00000014ec004ec010ec000ec00000014ec004ec010ec000ec0067000074008550124a0104a124281042800006000ec00074008550144a0104a1042800006000ec,
  0x8d400855016ca016aa008cc0002000ccc018cc008cc0124a0104a1242810428000060006000074008550170a000ec0168400a8b0124a0104a12428104280000700006000ec00074008550144a0104a,
  0x144a0104a1042800052000060010c00053000060010c000000150c0050c0110c0010c000000050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c004700000600250008cc00a50,
  0x170a0010c0005300007000060010c000250144a0104a1042800052000060010c00053000060010c0170a000000150c0050c0110c0010c000000150c0050c0110c0010c0067000053000060010c00025,
  0x142a0102a00c0a0000700006016840142a00e0a00c0a0000700006016840142a00c0a0000700006016840142a00c0a00a0a000070000600090000060007100052000060005300006000510000600051,
  0x52c0112c00490016840142a00c0a0000700006016840142a0102a00c0a0000700006016840142a00c0a00a0a000070000600290016840142a00c0a0000700006016840142a00c0a000070000601684,
  0x152c0012c000250012c000000152c0012c000000152c0052c0112c0012c00690000000152c0012c000250012c000000152c0012c000000152c0052c0112c0012c000000052c0112c0012c00000,
  0x600060000600006000060000010000600001000060027000e6a0e60800006000740085500c6a0c60800006000800002000d2c0192c0092c000250092c0007400855000060007400855016aa00890,
  0x2000ccc018cc008cc0144a0104a10428000060002000ccc018cc008cc0144a0124a124280000600040008540174a0170a016ca016aa0168a000070000600053000060005300006000600004000053,
  0x25008ec000520000600a500025000854016ca016aa008cc00025008cc0007400855016aa008500144a0124a0104a124281042800006000400002000ccc018cc008cc0124a0104a124281042800006,
  0x53000060002000cec018ec008ec0000600a50008cc0002000ccc018cc008cc00850000060005100006000400004000040008540174a0170a016ca016aa0168a0142a0000700006000400005300006,
  0x110c0010c000000150c0050c0110c0010c000000050c0110c0010c00470008540174a0170a016ca016aa0168a00e0a0080a000070000600045000450004500270000060025000053000060005300006,
  0x16aa008cc0002000ccc018cc008cc00040008540174a0170a016ca016aa0168a00e0a0000700006000530000600053000060006000053000060010c00053000060010c00053000060010c000000050c,
  0x110c0010c000000050c0110c0010c00470008540174a0170a016ca016aa0168a00e0a0080a0000700006000450004500045002700000600250008cc0002000ccc018cc008cc00a50008d400855016ca,
  0x170a016ca016aa0168a00e0a0000700006000530000600053000060006000053000060010c000010144a0104a1042800052000060010c00053000060010c000000050c0110c0010c000000150c0050c,
  0x4ec010ec000ec00000004ec010ec000ec00470008cc016ca0002000ccc018cc008cc0085000006000400002000ccc018cc008cc0002000ccc018cc008cc0002000ccc018cc008cc00040008540174a,
  0x67000074008550124a0104a124281042800006000ec00074008550144a0104a1042800006000ec000250144a0124a1242800006000ec00000014ec004ec010ec000ec00000004ec010ec00000014ec,
  0x170a000ec016c4014cb016aa0168a0124a0104a12428104280000700006000ec00074008550144a0104a1042800006000ec00074008550170a00000014ec004ec010ec000ec00000004ec010ec000ec,
  0x110c0010c000000050c0110c0010c004700000600250008cc0002000ccc018cc008cc00a50008d400855016ca016aa008cc0002000ccc018cc008cc0124a0104a124281042800006000600007400855,
  0x110c0010c000000050c0110c0010c0067000053000060010c000250144a0104a1042800052000060010c00053000060010c000000150c0050c0110c0010c000000050c0110c0010c000000150c0050c,
  0x700006000900000600071000520000600053000060005100006000510170a0010c0005300007000060010c000250144a0104a1042800052000060010c00053000060010c0170a000000150c0050c,
  0x16c4016aa0142a0000700006016c4016aa0142a0000700006016c4016aa0142a0102a0000700006016c4016aa0142a00e0a0000700006016c4016aa0142a00c0a0000700006016c4016aa0142a00a0a,
  0x250012c000000152c0012c000000152c0052c0012c00690000000152c0012c000250012c000000152c0012c000000152c0052c0012c016840142a00007000060052c000000152c0052c0012c00490,
  0x6000060000010000600001000060027000e6a0e60800006000740085500a6a0a60800006000800002000d2c0192c0092c000250092c0007400855016ca0007400855016aa00890000000152c0012c,
  0x8cc0144a0104a10428000060002000ccc018cc008cc0144a0124a124280000600040008540174a0170a016ca016aa0168a000070000600053000060005300006000600004000053000060006000060,
  0x16ca016aa008cc00025008cc0007400855016ca0002000ccc018cc008cc008500144a0124a0104a124281042800006000400002000ccc018cc008cc0124a0104a1242810428000060002000ccc018cc,
  0x104a12428104280000600040000400004000025008cc00040008540174a0170a016ca016aa0168a0142a00e0a00052000070000600025000520000600250008cc0002000ccc018cc008cc00a5000854,
  0x16aa0168a0142a00c0a0005200007000060005300006000530000600250008cc0002000ccc018cc008cc00a5000854016ca016aa008cc0007400855016aa0002000ccc018cc008cc008500144a0124a,
  0x16a4010ab00cab0168a0000700006008ac0002000cac018ac008ac0085010429000750c609000d6016a40168a0a6090000700006000b6000200004000040000400004000040008540174a0170a016ca,
  0x530000600053000060025000025008ac0002000cac018ac008ac00a50016c4010cb016aa0168a00a0a0000700006008ac0002000cac018ac008ac00025008ac016c4010cb016aa0168a0000700006,
  0x855000400002000cac018ac008ac0002000cac018ac008ac0002000cac018ac008ac00025008ac00040016c4010cb0168a00007000060005300006016c4010cb016aa0168a00007000060005300006,
  0x45000ec00000004ec010ec000ec00000004ec010ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00470008cc016ca00850000060005100006000510003200006002300085410429,
  0xec00470008cc0006000074008550170a000ec0168400c8b0000700006000ec00025000ec00074008550170a00000004ec010ec000ec00000014ec004ec010ec000ec0067000045000ec00025000ec,
  0x4ec010ec000ec00000014ec004ec010ec000ec0067000045000ec00025000ec00045000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec,
  0x110c000000050c0110c0010c000000150c0050c0110c0010c004900002500025000f300007000060002500025002900170a000ec0168400e0a0000700006000ec00025000ec00025000ec0170a00000,
  0x90c0007400855016ca0007400855016aa008900168400e0a00007000060010c000250010c000250010c000000050c0110c006900168400e0a00007000060010c000250010c000250010c000000050c,
  0x700006000740085500a6a0a60800072000060090c0007200006000740085500c6a0c60800072000060090c000720000600a900008000080000800008000080000800000600090000010000600d0c,
  0x8cc00a50008d400855016ca016aa008cc0002000ccc018cc008cc0006000080000800000600d0c0090c0007200006000800000600d0c0090c0007200006000800000600d0c0090c000720000600073,
  0x10c000250144a0104a1042800052000060010c00053000060010c000000050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c000000150c0050c0110c0010c004700000600250,
  0x5100006000510170a0010c0005300007000060010c000250144a0104a1042800052000060010c00053000060010c0170a000000050c0110c0010c000000150c0050c0110c0010c006700005300006,
  0x700006016840142a00e0a0000700006016840142a0102a00e0a0000700006016840142a00e0a00c0a0000700006016840142a00e0a00a0a000070000600090000060007100052000060005300006,
  0x152c0052c0112c0012c00490016840142a00e0a0000700006016840142a0102a00e0a0000700006016840142a00e0a00c0a0000700006016840142a00e0a00a0a000070000600290016840142a00e0a,
  0x855016aa00890000000152c0012c000250012c000000152c0012c000000052c0112c0012c00690000000152c0012c000250012c000000152c0012c000000052c0112c0012c000000052c0112c00000,
  0x6000060000600000100006000010000600001000060007000e6a0e60800006000740085500a6a0a60800006000800002000d2c0192c0092c000f300007000060092c000060007400855016ca00074,
  0x250144a00052000060010c000450010c000000050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c000000150c0050c0110c0010c00470000060006000040000530000600060,
  0x510000600051000060010c0005300007000060010c000250144a00052000060010c0168400007000060010c00006000000050c0110c0010c000000150c0050c0110c0010c0067000053000060010c,
  0x102a0000700006016840142a0102a0000700006016840142a0102a0000700006016840142a0102a00c0a0000700006016840142a0102a00a0a000070000600090000060007100052000060005300006,
  0x152c0052c0112c0012c00490016840142a0102a0000700006016840142a0102a00e0a0000700006016840142a0102a00c0a0000700006016840142a0102a00a0a000070000600290016840142a,
  0x12c016840142a0011200007000060012c000000152c0052c0112c0012c00690000000152c0012c000250012c016840142a0011200007000060012c000000152c0052c0112c0012c000000052c0112c,
  0x6000010000600001000060007000e6a0e60800006000740085500a6a0a60800006000800002000d2c0192c0092c000250092c0007400855016ca0007400855016aa00890000000152c0012c00025,
  0x50c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c000000150c0050c0110c0010c00470000060006000040000250124a1242800052000060006000060000600006000001,
  0x6000510170a0010c0005300007000060010c000250010c00053000060010c0170a000000050c0110c0010c000000150c0050c0110c0010c0067000053000060010c000250010c00053000060010c,
  0x12c000000052c0112c000000152c0052c0112c0012c0049000025000250000600025000250029000025000060002500025000250002500045000060009000052000060005300006000530000600051,
  0x92c0007400855016ca0007400855016aa00890000000152c0012c000250012c000000152c0012c000000052c0112c0012c00690000000152c0012c000250012c000000152c0012c000000052c0112c,
  0x700006000600004000080000800000600d2c0092c00006000800000600d2c0092c00006000800000600d2c0092c0000600001000060092c0000600001000060092c0000600a90000010000600d2c,
  0xec00025000ec00045000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00470008cc00040008540174a0170a016ca016aa0168a,
  0x4900002500025000f300007000060002500025002900170a000ec0168400e0a0000700006000ec00025000ec00025000ec0170a00000004ec010ec000ec00000014ec004ec010ec000ec0067000045,
  0x7000060010c000250010c000250010c000000050c0110c006900168400e0a00007000060010c000250010c000250010c000000050c0110c000000050c0110c0010c000000150c0050c0110c0010c,
  0xc6a0c60800072000060090c000720000600a900008000080000800008000080000800000600090000010000600d0c0090c000f300007000060007400855016ca0007400855016aa008900168400e0a,
  0x8cc0006000080000800000600d0c0090c0007200006000800000600d0c0090c0007200006000800000600d0c0090c0007200006000740085500a6a0a60800072000060090c00072000060007400855,
  0x4ec010ec000ec00000004ec010ec000ec00000004ec010ec00000014ec004ec010ec000ec00470008cc016aa0085000006000400002000ccc018cc008cc0002000ccc018cc008cc0002000ccc018cc,
  0x4ec010ec000ec00000014ec004ec010ec000ec0067000074008550124a0104a124281042800006000ec00074008550144a0104a1042800006000ec000250144a0124a1242800006000ec00000014ec,
  0x8cc0124a0104a1242810428000060006000074008550170a000ec0168400a8b0124a0104a12428104280000700006000ec00074008550144a0104a1042800006000ec00074008550170a00000014ec,
  0x10c000000150c0050c0110c0010c000000050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c004700000600250008cc00a50008d400855016ca016aa008cc0002000ccc018cc,
  0x104a1042800052000060010c00053000060010c0170a000000150c0050c0110c0010c000000150c0050c0110c0010c0067000053000060010c000250144a0104a1042800052000060010c0005300006,
  0xc0a0000700006016840142a00c0a0000700006016840142a00c0a00a0a0000700006000900000600071000520000600053000060005100006000510170a0010c0005300007000060010c000250144a,
  0x16840142a0102a00c0a0000700006016840142a00e0a00c0a0000700006016840142a00c0a00a0a000070000600290016840142a00c0a0000700006016840142a00c0a0000700006016840142a0102a,
  0x152c0052c0112c0012c00690000000152c0012c000250012c000000152c0012c000000152c0052c0112c0012c000000052c0112c0012c000000052c0112c00490016840142a00c0a0000700006,
  0x60007000e6a0e60800006000740085500c6a0c60800006000800002000d2c0192c0092c000250092c0007400855000060007400855016aa00890000000152c0012c000250012c000000152c0012c,
  0x18cc008cc0144a0124a124280000600040008540174a0170a016ca016aa0168a00007000060005300006000530000600060000400005300006000600006000060000600000100006000010000600001,
  0x25008cc0007400855016aa008500144a0124a0104a124281042800006000400002000ccc018cc008cc0124a0104a1242810428000060002000ccc018cc008cc0144a0104a10428000060002000ccc,
  0x510000600040000400004000025008cc00040008540174a0170a016ca016aa0168a0142a00e0a00c0a000520000700006000530000600025000520000600250008cc00a5000854016ca016aa008cc,
  0xe0a0080a00007000060004500045000450004500045000060007000006002500005300006000530000600053000060002000cec018ec008ec0000600a50008cc0002000ccc018cc008cc0085000006,
  0x600053000060006000053000060010c00053000060010c00053000060010c000000050c0110c0010c000000150c0050c0110c0010c000000050c0110c0010c004700085405c2c0170a016ca016aa,
  0x450004500006000700000600250008cc0002000ccc018cc008cc00a50008d400855016ca016aa008cc0002000ccc018cc008cc00040008540174a0170a016ca016aa0168a00e0a000070000600053,
  0x52000060010c00053000060010c000000050c0110c0010c000000150c0050c0110c0010c000000050c0110c0010c004700085405c2c0170a016ca016aa00e0a0080a0000700006000450004500045,
  0x18cc008cc0002000ccc018cc008cc0002000ccc018cc008cc00040008540174a0170a016ca016aa0168a00e0a0000700006000530000600053000060006000053000060010c000010144a0104a10428,
  0x1242800006000ec00000014ec004ec010ec000ec00000004ec010ec00000014ec004ec010ec000ec00000004ec010ec000ec00470008cc016ca0002000ccc018cc008cc0085000006000400002000ccc,
  0xec00074008550170a00000014ec004ec010ec000ec00000004ec010ec000ec0067000074008550124a0104a124281042800006000ec00074008550144a0104a1042800006000ec000250144a0124a,
  0x8cc0002000ccc018cc008cc0124a0104a1242810428000060006000074008550170a000ec016c4014cb016aa0168a0124a0104a12428104280000700006000ec00074008550144a0104a1042800006,
  0x10c000000150c0050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c000000050c0110c0010c004700000600250008cc0002000ccc018cc008cc00a50008d400855016ca016aa,
  0x144a0104a1042800052000060010c00053000060010c0170a000000150c0050c0110c0010c000000050c0110c0010c0067000053000060010c000250144a0104a1042800052000060010c0005300006,
  0x102a0000700006016c4016aa0142a00c0a0000700006016c4016aa0142a00a0a0000700006000900000600071000520000600053000060005100006000510170a0010c0005300007000060010c00025,
  0x250012c000000152c0012c000000152c0052c0012c016840142a00007000060052c000000152c0052c0012c00490016c4016aa0142a0000700006016c4016aa0142a0000700006016c4016aa0142a,
  0xa60800006000800002000d2c0192c0092c000250092c0007400855016ca0007400855016aa00890000000152c0012c000250012c000000152c0012c000000152c0052c0012c00690000000152c0012c,
  0x174a0170a016ca016aa0168a00007000060005300006000530000600060000400005300006000600006000060000600000100006000010000600001000060007000e6a0e60800006000740085500a6a,
  0x104a124281042800006000400002000ccc018cc008cc0124a0104a1242810428000060002000ccc018cc008cc0144a0104a10428000060002000ccc018cc008cc0144a0124a12428000060004000854,
  0xe0a000520000700006000530000600025000520000600250008cc0002000ccc018cc008cc00a5000854016ca016aa008cc00025008cc0007400855016ca0002000ccc018cc008cc008500144a0124a,
  0xa5000854016ca016aa008cc0007400855016aa0002000ccc018cc008cc008500144a0124a0104a12428104280000600040000400004000025008cc00040008540174a0170a016ca016aa0168a0142a,
  0x16aa00072000700007200032000060004000040000400004000040008540174a0170a016ca016aa0168a0142a00c0a0005200007000060005300006000530000600250008cc0002000ccc018cc008cc,
  0x700006016aa00072008540174a016ca016aa0168a0102a0000700006016aa00072008540174a0170a016ca0168a00a0a00007000060007200006008540174a0170a016ca016aa0080a0000700006,
  0x2000020000600085405c2c0170a016ca0168a00a0a0000700006008540170a016ca016aa0168a0142a0000700006016aa00072008540174a0170a016ca016aa0168a
]
private def s4 : State := State.mk 4 7581491135160768271814504567673804027941114 14717895177522160409658914104172054268915461 3286128085153018229747 12635148 44042894774 50312469942 2363489084444036304931 292733975779082268 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5)]
private def w4 : List Nat := [
  0xc8c0188c0088c00a5000006001310000600131001310006c000180006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c00430000060005100a2a0a2080000600031,
  0x450188c0088c00045016ca0188c0088c0002000c8c0188c0088c00850000250188c0088c0002001c8c0088c0000100006000060088c000060188c0088c000450188c0088c000450188c0088c00020,
  0xac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac004700000600131016ca0088c0128400007000060188c0088c,
  0x60006000025000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000025,
  0x2000c8c0188c0088c00a5000025016ca0088c0128400007000060188c0088c000250188c0088c00025016ca0188c0088c0002000c8c0188c0088c00850000060006c000060004000120000250006c,
  0x188c0088c0002000c8c0188c0088c00850000060006c0000600120001200000600040000250188c0088c0002001c8c0088c00001000060088c000060188c0088c000250188c0088c000450188c0088c,
  0x188c0088c0002001c8c0088c000250188c0088c000250188c0088c000450188c0088c0002000c8c0188c0088c00a5000025016ca0088c0168400007000060188c0088c000250188c0088c00025016ca,
  0x5c2c0170a016ca016aa0168a000060174a016ca016aa0168a0000700006001560006c0012000120000060012000006001200000600045000060006c0000600120001200000600120000060004000025,
  0x6001000010000006001000000600025000060006c0000601854017040150b016ca016aa0168a0108b0011200007000060104a10649008541042900006001110085500c2a0c208000060003100000,
  0x188c0088c00a50000250122a000060085410429000060003100855016ca0088c0168400007000060088c0002000c8c0188c0088c0002500855016ca0088c0002000c8c0188c0088c0085000e2a0e208,
  0xcc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00470000060005300006000530000600053000060005300006002500088c0002000c8c,
  0x10cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00670017440170a016ca016aa0168a0000700006000cc0000100006000cc000010124a0005200006,
  0x122a000060188c0088c0002000c8c0188c0088c00040000600000200006000cc016c4016aa0168a00007000060000100006000cc000010124a0005200006000cc00000004cc010cc000cc00000004cc,
  0x600040000000088c0106c000750240c0200c0150b0000605c2c0170a016ca016aa0168a0104b00006008550174a016ca016aa0168a00007000060088c000010000600895000060188c0088c00025,
  0x10cc000cc004700000600053000060005300006002500000100006008550174a016ca016aa0168a0000700006008ac000060005300006000530000600a500088c00850000060005100006000510122a,
  0x10cc000cc00670017440170a016ca016aa0168a0000700006000cc0000100006000cc000010124a124280005200006000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc,
  0x1744016ca016aa0168a00007000060000100006000cc000010124a124280005200006000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc,
  0x14cc004cc010cc000cc00000014cc004cc010cc000cc004700000600053000060005300006002500088c00a500089400855016ca0088c0168400007000060088c00040000600000200006000cc,
  0x14cc004cc010cc000cc00000014cc004cc010cc000cc00670017440170a016ca016aa0168a0000700006000cc0000100006000cc000010124a124280005200006000cc00000004cc010cc000cc,
  0xc8c0188c0088c00040000600000200006000cc01744016ca016aa0168a00007000060000100006000cc000010124a124280005200006000cc00000004cc010cc000cc00000014cc004cc010cc000cc,
  0x60088c008541042900855016ca0088c008500000600040017040150a014ea016ca014ca016aa0168a1042900006008550174a016ca016aa0168a00007000060088c0002000c8c0188c0088c00020,
  0x5200006000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc004700000600053000060005300006002500088c00a500089400855016ca0088c0168400007,
  0x10cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00670017440170a016ca016aa0168a0000700006000cc0000100006008550104a104280005200006000cc000250124a12428,
  0x600040000600000200006000cc016c4016aa0168a00007000060000100006008550104a104280005200006000cc000250124a124280005200006000cc00000014cc004cc010cc000cc00000004cc,
  0x40017040150a014ea016ca014ca016aa0168a1042900006008550174a016ca016aa0168a00007000060088c0002000c8c0188c0088c008550104a10428000060002000c8c0188c0088c0124a12428,
  0xa500089400855016ca0088c0168400007000060088c000010088c008550124a0104a1242810428000060002000c8c0188c0088c008500000600040000250c609008550124a0104a124281042800006,
  0x16aa0168a00007000060088c0002000c8c0188c0088c008550104a10428000060002000c8c0188c0088c0124a1242800006000010088c008550124a0104a1242810428000060002000c8c0188c0088c,
  0x104a000060005100006000510000600020000180006c000200004000040000250c609008550124a0104a124281042800006000400085405c2c0170a016ca016aa0168a1042900006008550174a016ca,
  0x108c0008c000000148c0048c0108c0008c004300124a000060144b00855016ca0086c0170a017440170a016ca016aa0168a0104a00007000060186c0086c0124a000060002000c6c0186c0086c00850,
  0x86c00a5000020017440170a016ca016aa0168a00007000060008c017440170a016ca016aa0168a0000700006000000148c0008c000000148c0008c000000148c0048c0108c0008c000000148c0048c,
  0x8c000000148c0048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c004300186c0086c0124a0000600025000060086c000060186c0086c0144a000060002000c6c0186c,
  0x6000400002000040017440170a016ca016aa0168a0005200007000060005300006002500170a0008c008540174a0170a016ca016aa0168a0104a00007000060008c000000148c0008c000000148c,
  0x600052000060025000855016ca000060088c0002000c8c0188c0088c008500006c000000146c0046c0106c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c004300144a0124a,
  0x40017040150a010ea010ca010aa0108a0144a00a0a0080a001120000700006008ac000520000600113000520000600a5001704016ca016aa010aa0168a0108a0144a0011200052000070000601854,
  0x14cc000cc00000014cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc004700174a00052000060005300006002500088c0002000c8c0188c0088c00a50,
  0x4500090000060007100000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0067001704016ca016aa0168a0000700006000cc00000,
  0x14ec004ec000ec0049000045016840080a000070000600045010840080a000070000600855016ca002900004500045008540442c0174a010ea016ca010ca016aa010aa0080a000070000600045,
  0x855000060107400075008550000600a9000000014ec000ec00000014ec000ec00000014ec004ec000ec00000014ec004ec000ec0069000000014ec000ec00000014ec000ec00000014ec004ec000ec,
  0xcc00000014cc000cc00000014cc000cc0006000060000600000100006008550146a0126a00e6a00c6a126480e6080c608000060008001074000750085500006010740007500855000060107400075,
  0x600025000060000601854008540011100855016ca000060088c0002000c8c0188c0088c008500006c000000146c0006c000000146c0006c00040000400006001704016ca016aa0168a0000700006,
  0x4300144a0124a0104a000060004000020000400004001704016ca016aa0168a0144a0005200007000060005300006002500170a0188c0088c0002000c8c0188c0088c00a5000100001000000600100,
  0x108c0008c000000048c0108c0008c004700170a0006c000000146c0006c000000146c0006c000000146c0006c000000046c0106c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c,
  0x8c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000000148c0008c000000148c0008c000000048c0108c0008c000000148c0048c,
  0x60005300006000530000600250018ac008ac0002000cac018ac008ac0002001cac00cac018ac008ac008500000600071000000148c0008c000000148c0008c000000148c0008c000000048c0108c,
  0x530000600250018ac008ac0002000cac018ac008ac0002001cac00cac018ac008ac00a50008540170a016ca016aa0168a0144a0000700006000400005300006000530000600a50001730005200007,
  0x6000074008550146a0126a00e6a14648126480e60800006010740085500c6a0c608000060004000040008540174a0170a016ca016aa0168a00e8b0144a00e0a001720005200007000060005300006,
  0x6c000000146c0006c000000146c0006c000000146c0046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c004300144a0124a0104a00006000400004000020000600006000060,
  0x16aa0168a0144a0005200007000060005300006002500188c0088c0002000c8c0188c0088c00a5000854016ca000060088c0107400855016ca0002000c8c0188c0088c008500170a0006c000000146c,
  0x5100006000510006c000000046c0106c0006c000000146c0046c0106c0006c004300122a0000600031000060003100e2a0e20800006000400004000040000200004000040008540174a0170a016ca,
  0x16c4014cb016aa0168a00c8b000070000600053000060005300006000530000600250016ca0088c008500000005c2c0170a016ca016aa0168a000060174a016ca016aa0168a00007000060015600006,
  0x5300006002500088c00a500089400855016ca016aa0088c0168400007000060088c0002000c8c0188c0088c000400168400c8b0000700006008ac0000600053000060005300006000530000600a50,
  0x6000cc000010124a124280005200006000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc004700000600053000060005300006,
  0x4cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00670017440170a016ca016aa0168a0000700006000cc00001000060104a1042800052,
  0x2000c8c0188c0088c00040000600000200006000cc016c4016aa0168a000070000600001000060104a104280005200006000cc000010124a124280005200006000cc00000004cc010cc000cc00000,
  0x8500124a0104a12428104280000600040017040150a016ca016aa0168a12429104290000600895008550174a016ca016aa0168a00007000060088c0002000c8c0188c0088c0002000c8c0188c0088c,
  0x88c00a5000006000400004000040008540174a0170a016ca016aa0168a00007000060088c000250088c00a5001684000070000600855016ca016aa0088c0168400007000060088c00025016aa0088c,
  0xc8c0188c0088c0104a10428000060002000c8c0188c0088c0124a12428000060002000c8c0188c0088c0124a0104a124281042800006000250088c0124a0104a1242810428000060002000c8c0188c,
  0x600025016ca0088c0124a0104a1242810428000060002000c8c0188c0088c00850017040150a016ca016aa0168a12429104290000600895008550174a016ca016aa0168a00007000060088c00020,
  0x4ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00670016ca016aa0088c017440170a016ca016aa0168a00007000060088c0002000c8c0188c0088c0124a0104a1242810428,
  0x700006000ac017440170a016ca016aa0168a00007000060000100006008550104a1042800006000ac000250124a1242800006000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac,
  0x104a1042800006000ac000250124a1242800006000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00470017440170a016ca016aa0168a,
  0x6000250124a124280005200006017440170a0150a016ca016aa0168a0080a001520000700006008550104a10428000520000600051000060005100006000510000600250000ac000010000600855,
  0x16ca016aa0168a0080a001520000700006008550124a0104a1242810428000520000600040017440152a0170a0150a016ca016aa0168a0080a001520000700006008550124a0104a124281042800052,
  0x6008550124a0104a12428104280005200006017440152a0170a0150a016ca016aa0168a00c0a001520000700006008550124a0104a124281042800052000060004000040017440152a0170a0150a,
  0x6000040017440152a0170a0150a016ca016aa0168a001520000700006008550104a104280005200006000250124a124280005200006017440152a0170a0150a016ca016aa0168a00e0a0015200007,
  0x168a0a6090000700006000b600032000060003000230017440170a016ca016aa0168a00007000060008c000000048c0108c0008c000000148c0048c0108c0008c006300006c00040000400004000040,
  0x16c4010cb016aa0168a000070000600025016c4010cb016aa0168a000d2000070000600025000250025010429000750c609000d6017440170a016ca016aa0168a0146b00152000070000600156016a4,
  0x6008d5008cc0002000ccc018cc008cc016c4010cb016aa0168a000d20000700006016a4010ab00cab0168a0000700006008cc0002000ccc018cc008cc00850016c4010cb0168a000070000600025,
  0xec00000004ec010ec00000004ec010ec000ec00470008cc016aa0002000ccc018cc008cc00850000320000600854104290085500040016c4010cb016aa0168a00a0a000d20000700006008cc00001,
  0xec0000600025000ec00025000ec0170a00000004ec010ec000ec00000004ec010ec000ec00670016a40168a0000700006000ec00025000ec00045000ec00000004ec010ec000ec00000004ec010ec,
  0xec00000004ec010ec000ec00470008cc0002000ccc018cc008cc00a50008d400855016ca016aa00006008cc00140008cc000060002000ccc018cc008cc0006000074008550170a00006000ec00140,
  0x45000ec0170a00000004ec010ec000ec00000004ec010ec000ec00670016a40168a0000700006000ec00025000ec00045000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec,
  0x52c0012c0069000025000250002500025000900007200006000700000600071000060007100006000740085500c6a0c608000060007100006000710170a00006000ec00140000ec0000600025000ec,
  0xd2c0192c0092c000250092c00a90001400092c000060002001d2c00d2c0192c0092c0007400855016ca01684000b20000700006008900015300007000060012c000250012c000250012c0000100006,
  0x12c00006000800052c000060049000080000800008000080000800008000006002900168400a0a0015200007000060092c0002001d2c00d2c0192c0092c0002001d2c00d2c0192c0092c0002001d2c,
  0x250012c00001000060052c0012c00001000060052c0012c004900002500025000250007400855000060009000072000060008000001000060012c0000600001000060012c0000600080000060052c,
  0x600290001400092c000060002001d2c00d2c0192c0092c000740085500006000740085500006008900015300007000060012c000250012c000250012c00001000060052c0012c00690000250012c,
  0x7200006000250007200006000700146a00006000600008000074008550000600074008550000600074008550000600074008550000600074008550000600a90000800008000080000800008000080,
  0x25000250002500025000900146a000060006000040008540170a016ca016aa0168a0146a0017200007000060002500006000250000600025000060002500006000250000600250000720000600025,
  0x190c0090c000250090c00a900002001d0c0090c0002001d0c00d0c0190c0090c0007400855016ca0007400855016aa00890001400010c000250010c000250010c00001000060050c0010c0069000025,
  0x80000060050c0010c00006000800050c000060049000080000800008000080000800008000006002900002001d0c0090c0002001d0c00d0c0190c0090c0002000d0c0190c0090c0002001d0c00d0c,
  0x1000060050c0010c006900002500025000250002500025000900146a00006000600008000140000060010c0000600001000060010c0000600001000060010c0000600080000060050c0010c00006,
  0x2001d0c00d0c0190c0090c0002000d0c0190c0090c000250090c00a900002001d0c0090c0002000d0c0190c0090c0007400855016ca0007400855016aa00890001400010c000250010c000250010c,
  0x10c0000600080000060050c0010c0000600080000060050c0010c00006000800050c000060049000080000800008000080000800008000006002900002001d0c0090c0002001d0c00d0c0190c0090c,
  0x50c0110c0049000025000250002500025000250029000006000510146a00006000740085500c6a0c6080000600060000600008000140000060010c0000600001000060010c000060000100006,
  0x7400855016ca0007400855016aa00890001400010c000250010c000250010c000000050c0110c0010c00690001400010c000250010c000250010c000000050c0110c0010c000000050c0110c0010c,
  0xd0c0090c000060002001d0c00d0c0090c000060002001d0c00d0c0090c00006000250090c0000600a9000080000800008000080000800008000006000900002001d0c0090c0002001d0c00d0c0090c,
  0x168a0146a0017200007000060005300006000530000600053000060006000025000720000600025000720000600025000720000600070000060025000006000800002001d0c0090c000060002001d0c,
  0x168a0000700006008cc0002000ccc018cc008cc0002000ccc018cc008cc0002000ccc018cc008cc00060000600006000060000400004000040000010124a124280000600040008540170a016ca016aa,
  0x6000250025010429000750c609000d6017440170a016ca016aa0168a0146b00152000070000600156000320000600030016a40168a0a6090000700006000b60002000040008540170a016ca016aa,
  0x16a4010ab00cab0168a0000700006008cc0002000ccc018cc008cc00850016c4010cb016aa0168a000070000600025016c4010cb016aa0168a000070000600025016c4010cb016aa0168a000d200007,
  0x7000072000320000600854104290085500040016c4010cb016aa0168a00a0a000d20000700006008cc0000100006008d5008cc0002000ccc018cc008cc016c4010cb016aa0168a000d20000700006,
  0x72008540174a0170a016aa0168a00e0a00c0a00007000060174a00072008540174a0170a0168a00c0a00a0a00007000060174a00072008540174a0170a016aa00c0a0080a00007000060174a00072,
  0x720003200006000600085405c2c0174a0170a016ca0168a00c0a0000700006008540174a0170a016aa0168a00c0a00007000060174a00072008540174a016aa0168a0102a00c0a00007000060174a,
  0x70000600072008540174a0170a016ca016aa0168a00e0a000070000600072008540174a0170a016ca0168a00a0a000070000600072008540174a0170a016ca016aa0080a00007000060007200070,
  0x106c0006c004300142a00006000200002000020000600085405c2c0174a0170a016ca0168a0000700006008540174a0170a016ca016aa0168a000070000600072008540174a016ca016aa0168a0102a,
  0xac00470016ca016aa0088c0002000c8c0188c0088c0002000c8c0188c0088c00025016ca0088c00850000060013100006000510000600051001310006c000000046c0106c0006c000000146c0046c,
  0x4ac010ac000ac00000014ac004ac010ac000ac0067000025000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac,
  0x10144a0104a14428104280005200006002500088c00a500006000025000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac,
  0x250002500250000060006c00006000400002000c8c0188c0088c0002001c8c0088c0002000c8c0188c0088c0002000c8c0188c0088c0004000045000060004500006000250144a144280005200006,
  0x8500144a0104a14428104280000600120001200000600120000060004000025016ca016aa0088c0002000c8c0188c0088c0002000c8c0188c0088c00025016ca0088c0085000025000250152a00025,
  0x104a144281042800006000250088c0144a0104a1442810428000060002000c8c0188c0088c00a50000060004000040000400002001c8c0088c000250088c00a5000854016ca016aa0088c000010088c,
  0x144a0104a1442810428000060002000c8c0188c0088c008500002000c8c0188c0088c0104a10428000060002001c8c0088c0002000c8c0188c0088c0144a14428000060002000c8c0188c0088c0144a,
  0x600894008550104a10428000060005100006000510000600051016ca016aa0088c0002000c8c0188c0088c0104a10428000060002000c8c0188c0088c0144a0104a144281042800006000010088c,
  0x1200012000006001200000600025000060006c00006000400004000040000400004000040008540144a0104a14428104280000600040008540144a0104a14428104280000600894008550144a14428,
  0x4ac010ac000ac00000004ac010ac000ac00000004ac010ac00000004ac010ac000ac004700088c016aa0002000c8c0188c0088c00850017440170a016ca016aa0168a144290000700006001560006c,
  0x170a00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000045000ac0000100006000b500006000ac00045000ac00000,
  0x89400855016ca016aa0088c0002000c8c0188c0088c0002000c8c0188c0088c0006000074008550170a000ac016a4014ab0168a0000700006000ac0000100006000b5000ac00006000ac0007400855,
  0xac0170a00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000025001360088c0002000c8c0188c0088c00a50,
  0x7400855000b400075000b60126a0000600071000060007100006000740085500c6a0c608000060007100006000710170a000ac016a40168a0000700006000ac0002500006000ac00006000ac00045,
  0x75000b60126a00006000740085500c6a0c6080000600060000600007400855000b400075000b60126a00006000600007400855000b400075000b60126a000060007400855000b400075000b600006,
  0x600053000060005300006000530000600250000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700006000060000600007400855000b4,
  0x16aa0168a00007000060005300006000530000600053000060005300006000530000600250000ac000250000600006000ac00040008540174a0170a016ca016aa0168a0000700006000530000600045,
  0x46c0106c0006c004300142a0122a00006000200001800020000400002000c8c0188c0088c0002500006000060088c0002000c8c0188c0088c0002000c8c0188c0088c0006000040017440170a016ca,
  0x108c0008c000000048c0108c0008c000000148c0048c0108c0008c00630017440170a016ca016aa0168a144290000700006001560006c000000046c0106c0006c000000046c0106c0006c000000146c,
  0x20000200002000018000000048c
]
private def s5 : State := State.mk 4 7581491135160768271814504567110854074454266 14717895177522160409658914104172054268915461 3249234597005330691059 12635148 42969148854 58902408630 2363489084444036304931 292733975779082268 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5)]
private def w5 : List Nat := [
  0x48c0108c0008c000000148c0048c0108c0008c006300006c000000046c0106c0006c000000146c0046c0106c0006c004300142a0122a00e2a0e20800006000180082a0820800006000310084c00006,
  0x4ec010ec000ec00470008cc016aa016840000700006008cc00850017440170a016ca016aa0168a14429000070000600156016840142a086090000700006000960003200006002300003000000,
  0xec00025000ec00074008550170a00000004ec010ec000ec00000004ec010ec000ec0067000045000ec00025000ec00045000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec,
  0x10ec000ec00000004ec010ec000ec00470008cc00a50008d400855016ca016aa008cc0002000ccc018cc008cc0002000ccc018cc008cc0006000074008550170a000ec016a4014ab0168a0000700006,
  0xec016840148b0000700006000ec00025000ec00045000ec0170a00000004ec010ec000ec00000004ec010ec000ec0067000045000ec00025000ec00045000ec00000004ec010ec000ec00000004ec,
  0xe8a0142a00a0a00172000070000600025000060002500006000250000600025000060025000006000740085500a8a000060009100072000060027000006000740085500a6a0a60800006000710170a,
  0xec00045000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0006000060000600006000060000800008000025000060004001684,
  0x25000060002500006000900086a00006000710170a000ec016a40168a0000700006000ec00025000ec00045000ec0170a00000004ec010ec000ec00000004ec010ec000ec0067000045000ec00025,
  0x16a40168a0080a00007000060010c000250010c000250010c00001000060050c0010c00001000060050c0010c016840142a00007000060050c004900002500006000250000600025000060002500006,
  0x190c0000600a90000060002000d0c0190c0002000d0c0190c0007400855016ca0007400855016aa00890016a40168a0080a00007000060010c000250010c000250010c00001000060050c0010c00690,
  0x510000600051000060005100072000060027000006000740085500c6a0c60800006000800002000d0c0190c000060002000d0c0190c000060002000d0c0190c000060002000d0c0190c0000600025,
  0x2500025002f00085405c2c0170a016ca0142a00e0a00a0a0017200007000060002500006000250002500025008540174a0170a016ca0168a00a8a0142a00e0a000b2000070000600025000f000006,
  0x12c000000152c0052c0112c0012c006f0016a4014ab0168a00a0a00007000060012c000010012c000250012c000000052c0112c004f0016a400eab0168a0142a00e0a00a0a00172000070000600025,
  0x142a00a0a00007000060002001d2c00d2c0192c0092c0007400855016ca016a400a8a0142a000b2000070000600001000060092c008f0016a4014ab0168a00a0a00007000060012c000010012c00025,
  0x250011000006000e00002001d2c00d2c0192c0092c000060002001d2c00d2c0192c0092c000060002001d2c00d2c0192c0092c00006000250092c00006000250092c0000600af0008540170a016ca,
  0x112c00710016a4014ab0168a00a0a00007000060112c000000052c0112c000000052c0112c005100002500025003100002500006000250002501704016ca0168a00a8a0142a0102a000b20000700006,
  0x1000002001d2c00d2c0192c0092c000060002001d2c00d2c0192c0092c00006000250092c00006000250092c0000600b10016a4014ab0168a00a0a00007000060112c000000052c0112c000000052c,
  0x142a00e0a00a0a00172000070000600025000060002500025000740085500006008540174a0170a016ca0168a00a8a0142a00e0a000b2000070000600025000f00000600040000010124a1242800006,
  0x1000060012c00001000060012c00001000060012c000000052c0112c004f0016a400eab0168a0142a00e0a00a0a0017200007000060002500025000740085500006002f00085405c2c0170a016ca,
  0x740085500006016a400a8a0142a000b2000070000600a840142a00a0a0009200007000060092c008f000001000060012c00001000060012c00001000060012c000000152c0052c0112c0012c006f0,
  0x1d2c00d2c0192c0092c000060002001d2c00d2c0192c0092c000060007400855000060007400855000060092c0000600af0008540170a016ca0142a00a0a00007000060002001d2c00d2c0192c0092c,
  0x124280000600040016a40168a0142a00a0a00172000070000600053000060005300006000530000600250000060004000040000010124a1242800006000e00002001d2c00d2c0192c0092c0000600020,
  0x74008550000600040008540174a0170a016ca016aa00eaa0168a0142a00c0a0017200007000060002500006000250000600025000060025000006000b10007200006000400004000040000010124a,
  0x860900007000060009600032000060023000020000400002000ccc018cc008cc0002000ccc018cc008cc0002000ccc018cc008cc0002000ccc018cc008cc0006000060000600006000060000a0000a0,
  0x10ec000ec00000004ec010ec000ec00000004ec010ec00000004ec010ec000ec00470008cc016aa016840000700006008cc00850017440170a016ca016aa0168a14429000070000600156016840142a,
  0x74008550170a000ec016a4014ab0168a0000700006000ec00025000ec00074008550170a00000004ec010ec000ec00000004ec010ec000ec0067000045000ec00025000ec00045000ec00000004ec,
  0xec00045000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc00a50008d400855016ca016aa008cc0002000ccc018cc008cc0002000ccc018cc008cc00060,
  0x60007000006000740085500a6a0a60800006000710170a000ec016840000700006000ec00025000ec00045000ec0170a00000004ec010ec000ec00000004ec010ec000ec0067000045000ec00025,
  0x250000600040008540174a0170a016ca00e8a0142a00a0a00172000070000600025000060002500006000250000600025000060007400855000060025000006000740085500a8a000060009100072,
  0x67000045000ec00025000ec00045000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc00060000600006000060000600008000080,
  0x60050c0010c016840142a00007000060050c004900086a00006000710170a000ec016a40168a0000700006000ec00025000ec00045000ec0170a00000004ec010ec000ec00000004ec010ec000ec,
  0x16aa00890016a40168a0080a00007000060010c000250010c000250010c00001000060050c0010c00690016a40168a0080a00007000060010c000250010c000250010c00001000060050c0010c00001,
  0x2000d0c0190c000060002000d0c0190c00006000250190c0000600a900008000080000800008000080000800000600290000060002000d0c0190c0002000d0c0190c0007400855016ca0007400855,
  0x7000060002500006000250002500025000f000006000510000600051000060005100072000060007000006000740085500c6a0c60800006000800002000d0c0190c000060002000d0c0190c00006,
  0x174a0170a016ca0142a00e0a00a0a001720000700006000250002500025008540174a0170a016ca0168a00a8a0142a00e0a000b2000070000600025002f0016a400eab0168a0142a00e0a00a0a00172,
  0x8f0016a40168a00a0a00007000060012c000010012c000250012c000000152c0052c0112c0012c006f0016a40168a00a0a00007000060012c000010012c000250012c000000052c0112c004f000854,
  0x6000250092c00006000250092c0000600af0008540170a016ca0142a00a0a00007000060002001d2c00d2c0192c0092c0007400855016ca016a400a8a0142a000b2000070000600001000060092c,
  0xa8a0142a0102a000b200007000060002500310000250000600025000250011000006000e00002001d2c00d2c0192c0092c000060002001d2c00d2c0192c0092c000060002001d2c00d2c0192c0092c,
  0xb10016a40168a00a0a00007000060112c000000052c0112c000000052c0112c00710016a40168a00a0a00007000060112c000000052c0112c000000052c0112c00510000250002501704016ca0168a,
  0x60002500025000740085500006000f00000600040000010124a1242800006001000002001d2c00d2c0192c0092c000060002001d2c00d2c0192c0092c00006000250092c00006000250092c00006,
  0xa0a0017200007000060002500025000740085500006008540174a0170a016ca0168a00a8a0142a00e0a000b2000070000600025002f0016a400eab0168a0142a00e0a00a0a00172000070000600025,
  0x12c00001000060012c00001000060012c000000152c0052c0112c0012c006f000001000060012c00001000060012c00001000060012c000000052c0112c004f0008540174a0170a016ca0142a00e0a,
  0xaf0008540170a016ca0142a00a0a00007000060002001d2c00d2c0192c0092c000740085500006016a400a8a0142a000b2000070000600a840142a00a0a0009200007000060092c008f00000100006,
  0x40000010124a1242800006000e00002001d2c00d2c0192c0092c000060002001d2c00d2c0192c0092c000060002001d2c00d2c0192c0092c000060007400855000060007400855000060092c00006,
  0x124280000600040008540174a0170a016ca0142a00a0a001720000700006000530000600053000060005300006000a0000a000074008550000600025000060002500006000b100006002500000600040,
  0x40008540174a0170a016aa00eaa0142a00c0a00172000070000600025000060002500006000250000600074008550000600025000060025000006000b10007200006000400004000040000010124a,
  0x600070000720003200006000400002000ccc018cc008cc0002000ccc018cc008cc0002000ccc018cc008cc0002000ccc018cc008cc0006000060000600006000060000a0000a0000740085500006,
  0x174a016ca016aa0102a0080a00007000060174a016aa00072008540174a0170a016ca016aa00e0a0080a00007000060174a016aa00072008540174a0170a016ca00a0a0080a00007000060174a00072,
  0x5c2c0170a016ca0168a0142a00a0a0080a0000700006008540170a016ca016aa0142a0080a0000700006016aa0007200006008540174a0170a016ca016aa0080a00007000060174a016aa0007200854,
  0x2000020000200002000020000200006000854
]
private def s6 : State := State.mk 4 6187694560090345048639308811678753470042362 16111691752592583632834109859604154873327365 3249225589806075950067 12635148 42952371638 58902408630 2363489084444036304931 292733975779082268 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5)]
private def w6 : List Nat := [
  0x16000006
]
set_option maxHeartbeats 0 in
private lemma start0 : subLeaves9.drop 11 = [s5, s6] := by decide +kernel

set_option maxHeartbeats 0 in
private lemma out0 : ∃ certs : List PackedStream, checkStates (subLeaves9.drop 11) certs = true := by
  have h0 : chkP s0 4328 w0 [] = true := by decide +kernel
  have r0 : CanRefute s0 := chkP_sound h0 (List.forall_mem_nil _)
  have h1 : chkP s1 4705 w1 [] = true := by decide +kernel
  have r1 : CanRefute s1 := chkP_sound h1 (List.forall_mem_nil _)
  have h2 : chkP s2 2643 w2 [] = true := by decide +kernel
  have r2 : CanRefute s2 := chkP_sound h2 (List.forall_mem_nil _)
  have h3 : chkP s3 3803 w3 [] = true := by decide +kernel
  have r3 : CanRefute s3 := chkP_sound h3 (List.forall_mem_nil _)
  have h4 : chkP s4 3686 w4 [s0, s1, s2, s3] = true := by decide +kernel
  have r4 : CanRefute s4 := chkP_sound h4 (List.forall_mem_cons.mpr ⟨r0, List.forall_mem_cons.mpr ⟨r1, List.forall_mem_cons.mpr ⟨r2, List.forall_mem_cons.mpr ⟨r3, List.forall_mem_nil _⟩⟩⟩⟩)
  have h5 : chkP s5 1576 w5 [s4] = true := by decide +kernel
  have r5 : CanRefute s5 := chkP_sound h5 (List.forall_mem_cons.mpr ⟨r4, List.forall_mem_nil _⟩)
  have h6 : chkP s6 2 w6 [] = true := by decide +kernel
  have r6 : CanRefute s6 := chkP_sound h6 (List.forall_mem_nil _)
  apply exists_states
  rw [start0]
  exact List.forall_mem_cons.mpr ⟨r5, List.forall_mem_cons.mpr ⟨r6, List.forall_mem_nil _⟩⟩

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 :=
  out0
