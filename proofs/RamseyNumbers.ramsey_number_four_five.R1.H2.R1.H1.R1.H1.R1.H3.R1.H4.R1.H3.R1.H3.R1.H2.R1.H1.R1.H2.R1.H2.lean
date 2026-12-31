import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1

-- Credit: @ordinarybob

/-!
Linear resolution refutation certificate for `RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2`.
Decomposes `cube2 ++ baseF` via `R45Leaf.split_var` into compact sub-cubes,
each verified independently in the Lean kernel using an 8-ary `OTree` resolution checker.
-/

namespace R45Leaf

private def sat (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)

private def validCl (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ sat a c.1 c.2

private lemma land_comm_local (x y : Nat) : x &&& y = y &&& x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_comm]

private lemma lor_comm_local (x y : Nat) : x ||| y = y ||| x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm]

private lemma testBit_eq_false_of_land_zero {x y : Nat} (h : x &&& y = 0) {v : Nat}
    (hx : x.testBit v = true) : y.testBit v = false := by
  have h0 : (x &&& y).testBit v = false := by rw [h]; simp
  rw [Nat.testBit_and, hx, Bool.true_and] at h0
  exact h0

private lemma exists_pow_two_of_land_pred_zero :
    ∀ d : Nat, d ≠ 0 → d &&& (d - 1) = 0 → ∃ v : Nat, d = 2 ^ v := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hland
    by_cases h1 : d = 1
    · exact ⟨0, h1⟩
    have hmod : d % 2 = 0 := by
      by_contra hodd
      let k := d / 2
      have hdk : d = 2 * k + 1 := by omega
      have hpred : d - 1 = 2 * k := by omega
      have heq : d &&& (d - 1) = 2 * k := by
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero =>
          rw [Nat.testBit_and, hpred]
          simp [Nat.testBit_zero]
        | succ j =>
          rw [Nat.testBit_and, hpred, hdk, Nat.testBit_succ, Nat.testBit_succ]
          have h1' : (2 * k + 1) / 2 = k := by omega
          have h2' : (2 * k) / 2 = k := by omega
          rw [h1', h2', Bool.and_self]
      rw [hland] at heq
      omega
    let k := d / 2
    have hdk : d = 2 * k := by omega
    have hknz : k ≠ 0 := by omega
    have hkland : k &&& (k - 1) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hi : (d &&& (d - 1)).testBit (i + 1) = false := by rw [hland]; simp
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ] at hi
      have hd1 : d / 2 = k := by omega
      have hd2 : (d - 1) / 2 = k - 1 := by omega
      rw [hd1, hd2] at hi
      rw [Nat.testBit_and, Nat.zero_testBit]
      exact hi
    obtain ⟨v, hv⟩ := ih k (by omega) hknz hkland
    refine ⟨v + 1, ?_⟩
    rw [hdk, hv, pow_succ']

private lemma resDir_sound {a : Nat → Bool} {c1 c2 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2)
    (hd2 : c1.2 &&& c2.1 = 0) (hd1ne : c1.1 &&& c2.2 ≠ 0)
    (hpow : (c1.1 &&& c2.2) &&& ((c1.1 &&& c2.2) - 1) = 0) :
    validCl a ((c1.1 ||| c2.1) ^^^ (c1.1 &&& c2.2), (c1.2 ||| c2.2) ^^^ (c1.1 &&& c2.2)) := by
  set d1 := c1.1 &&& c2.2 with hd1def
  obtain ⟨v, hv⟩ := exists_pow_two_of_land_pred_zero d1 hd1ne hpow
  have hdv : ∀ w, d1.testBit w = decide (v = w) := by
    intro w; rw [hv, Nat.testBit_two_pow]
  have hp1v : c1.1.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.1
  have hn2v : c2.2.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.2
  have hn1v : c1.2.testBit v = false := testBit_eq_false_of_land_zero h1.1 hp1v
  have hp2v : c2.1.testBit v = false := by
    have h0 : (c2.1 &&& c2.2).testBit v = false := by rw [h2.1]; simp
    rw [Nat.testBit_and, hn2v, Bool.and_true] at h0; exact h0
  constructor
  · apply Nat.eq_of_testBit_eq
    intro w
    rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
        Nat.testBit_or, Nat.testBit_or, hdv]
    by_cases hvw : v = w
    · subst hvw
      simp [hp1v, hn2v, hn1v, hp2v]
    · simp only [decide_eq_false hvw, Bool.xor_false]
      have h12 : (c1.1 &&& c1.2).testBit w = false := by rw [h1.1]; simp
      have h22 : (c2.1 &&& c2.2).testBit w = false := by rw [h2.1]; simp
      have h12' : (c1.1 &&& c2.2).testBit w = false := by rw [← hd1def, hdv]; simp [hvw]
      have h21' : (c1.2 &&& c2.1).testBit w = false := by rw [hd2]; simp
      rw [Nat.testBit_and] at h12 h22 h12' h21'
      revert h12 h22 h12' h21'
      cases c1.1.testBit w <;> cases c2.1.testBit w <;>
        cases c1.2.testBit w <;> cases c2.2.testBit w <;> simp
  · cases hav : a v
    · obtain ⟨w, hw⟩ := h1.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨_, ha⟩ | ⟨hn, _⟩
        · rw [hav] at ha; cases ha
        · rw [hn1v] at hn; cases hn
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
    · obtain ⟨w, hw⟩ := h2.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨hp, _⟩ | ⟨_, ha⟩
        · rw [hp2v] at hp; cases hp
        · rw [hav] at ha; cases ha
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp

private def resStep (p1 n1 p2 n2 : Nat) : Nat × Nat :=
  let d1 := Nat.land p1 n2
  let d2 := Nat.land n1 p2
  match Nat.beq d2 0 with
  | true =>
    match Nat.beq d1 0 with
    | false =>
      match Nat.beq (Nat.land d1 (Nat.sub d1 1)) 0 with
      | true => (Nat.xor (Nat.lor p1 p2) d1, Nat.xor (Nat.lor n1 n2) d1)
      | false => (p1, n1)
    | true => (p1, n1)
  | false =>
    match Nat.beq d1 0 with
    | true =>
      match Nat.beq (Nat.land d2 (Nat.sub d2 1)) 0 with
      | true => (Nat.xor (Nat.lor p1 p2) d2, Nat.xor (Nat.lor n1 n2) d2)
      | false => (p1, n1)
    | false => (p1, n1)

private theorem resStep_sound {a : Nat → Bool} {p1 n1 p2 n2 : Nat}
    (h1 : validCl a (p1, n1)) (h2 : validCl a (p2, n2)) :
    validCl a (resStep p1 n1 p2 n2) := by
  unfold resStep
  dsimp only
  cases he1 : Nat.beq (Nat.land n1 p2) 0 with
  | true =>
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | true => exact h1
    | false =>
      cases he3 : Nat.beq (Nat.land (Nat.land p1 n2) (Nat.sub (Nat.land p1 n2) 1)) 0 with
      | false => exact h1
      | true =>
        exact resDir_sound h1 h2 (Nat.eq_of_beq_eq_true he1)
          (Nat.ne_of_beq_eq_false he2) (Nat.eq_of_beq_eq_true he3)
  | false =>
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | false => exact h1
    | true =>
      cases he3 : Nat.beq (Nat.land (Nat.land n1 p2) (Nat.sub (Nat.land n1 p2) 1)) 0 with
      | false => exact h1
      | true =>
        have hcomm : p2 &&& n1 = n1 &&& p2 := land_comm_local _ _
        have hsym := resDir_sound h2 h1
          (by rw [land_comm_local]; exact Nat.eq_of_beq_eq_true he2)
          (by rw [hcomm]; exact Nat.ne_of_beq_eq_false he1)
          (by rw [hcomm]; exact Nat.eq_of_beq_eq_true he3)
        rw [lor_comm_local p2 p1, lor_comm_local n2 n1, hcomm] at hsym
        exact hsym

private inductive OTree (α : Type) where
  | leaf (v : α)
  | node (c0 c1 c2 c3 c4 c5 c6 c7 : OTree α)

private def OTree.mkD {α : Type} (a : α) : Nat → OTree α
  | 0 => .leaf a
  | d + 1 => let s := OTree.mkD a d; .node s s s s s s s s

private def OTree.get {α : Type} : OTree α → Nat → α
  | .leaf v, _ => v
  | .node c0 c1 c2 c3 c4 c5 c6 c7, k =>
    let k' := Nat.div k 8
    match Nat.mod k 8 with
    | 0 => c0.get k'
    | 1 => c1.get k'
    | 2 => c2.get k'
    | 3 => c3.get k'
    | 4 => c4.get k'
    | 5 => c5.get k'
    | 6 => c6.get k'
    | _ => c7.get k'

private def OTree.set {α : Type} : OTree α → Nat → α → OTree α
  | .leaf _, _, x => .leaf x
  | .node c0 c1 c2 c3 c4 c5 c6 c7, k, x =>
    let k' := Nat.div k 8
    match Nat.mod k 8 with
    | 0 => .node (c0.set k' x) c1 c2 c3 c4 c5 c6 c7
    | 1 => .node c0 (c1.set k' x) c2 c3 c4 c5 c6 c7
    | 2 => .node c0 c1 (c2.set k' x) c3 c4 c5 c6 c7
    | 3 => .node c0 c1 c2 (c3.set k' x) c4 c5 c6 c7
    | 4 => .node c0 c1 c2 c3 (c4.set k' x) c5 c6 c7
    | 5 => .node c0 c1 c2 c3 c4 (c5.set k' x) c6 c7
    | 6 => .node c0 c1 c2 c3 c4 c5 (c6.set k' x) c7
    | _ => .node c0 c1 c2 c3 c4 c5 c6 (c7.set k' x)

private def OTree.All {α : Type} (P : α → Prop) : OTree α → Prop
  | .leaf v => P v
  | .node c0 c1 c2 c3 c4 c5 c6 c7 =>
    c0.All P ∧ c1.All P ∧ c2.All P ∧ c3.All P ∧ c4.All P ∧ c5.All P ∧ c6.All P ∧ c7.All P

private lemma OTree.all_mkD {α : Type} {P : α → Prop} {a : α} (ha : P a) :
    ∀ d, (OTree.mkD a d).All P
  | 0 => ha
  | d + 1 =>
    let h := OTree.all_mkD ha d
    ⟨h, h, h, h, h, h, h, h⟩

private lemma OTree.get_all {α : Type} {P : α → Prop} :
    ∀ (t : OTree α), t.All P → ∀ k, P (t.get k)
  | .leaf v, hv, _ => hv
  | .node c0 c1 c2 c3 c4 c5 c6 c7, ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩, k => by
    unfold OTree.get
    dsimp only
    match Nat.mod k 8 with
    | 0 => exact c0.get_all h0 _
    | 1 => exact c1.get_all h1 _
    | 2 => exact c2.get_all h2 _
    | 3 => exact c3.get_all h3 _
    | 4 => exact c4.get_all h4 _
    | 5 => exact c5.get_all h5 _
    | 6 => exact c6.get_all h6 _
    | _ + 7 => exact c7.get_all h7 _

private lemma OTree.set_all {α : Type} {P : α → Prop} :
    ∀ (t : OTree α), t.All P → ∀ k x, P x → (t.set k x).All P
  | .leaf _, _, _, _, hx => hx
  | .node c0 c1 c2 c3 c4 c5 c6 c7, ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩, k, x, hx => by
    unfold OTree.set
    dsimp only
    match Nat.mod k 8 with
    | 0 => exact ⟨c0.set_all h0 _ _ hx, h1, h2, h3, h4, h5, h6, h7⟩
    | 1 => exact ⟨h0, c1.set_all h1 _ _ hx, h2, h3, h4, h5, h6, h7⟩
    | 2 => exact ⟨h0, h1, c2.set_all h2 _ _ hx, h3, h4, h5, h6, h7⟩
    | 3 => exact ⟨h0, h1, h2, c3.set_all h3 _ _ hx, h4, h5, h6, h7⟩
    | 4 => exact ⟨h0, h1, h2, h3, c4.set_all h4 _ _ hx, h5, h6, h7⟩
    | 5 => exact ⟨h0, h1, h2, h3, h4, c5.set_all h5 _ _ hx, h6, h7⟩
    | 6 => exact ⟨h0, h1, h2, h3, h4, h5, c6.set_all h6 _ _ hx, h7⟩
    | _ + 7 => exact ⟨h0, h1, h2, h3, h4, h5, h6, c7.set_all h7 _ _ hx⟩

private def filterMaskAux {α : Type} : Nat → List α → List α → List α
  | _, [], acc => acc.reverse
  | m, c :: cs, acc =>
    match Nat.beq (Nat.mod m 2) 0 with
    | true => filterMaskAux (Nat.div m 2) cs acc
    | false => filterMaskAux (Nat.div m 2) cs (c :: acc)

private def filterMask {α : Type} (m : Nat) (cs : List α) : List α :=
  filterMaskAux m cs []

private lemma mem_filterMaskAux {α : Type} :
    ∀ (cs acc : List α) (m : Nat) (x : α),
      x ∈ filterMaskAux m cs acc → x ∈ cs ∨ x ∈ acc
  | [], acc, _, x, hx => by
    simp [filterMaskAux] at hx
    exact Or.inr hx
  | c :: cs, acc, m, x, hx => by
    unfold filterMaskAux at hx
    cases h : Nat.beq (Nat.mod m 2) 0
    · rw [h] at hx
      rcases mem_filterMaskAux cs (c :: acc) _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h3
    · rw [h] at hx
      rcases mem_filterMaskAux cs acc _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · exact Or.inr h2

private lemma mem_filterMask {α : Type} {m : Nat} {cs : List α} {x : α}
    (hx : x ∈ filterMask m cs) : x ∈ cs := by
  rcases mem_filterMaskAux cs [] m x hx with h | h
  · exact h
  · cases h

private def loadTreeAux {α : Type} : OTree α → Nat → List α → OTree α
  | t, _, [] => t
  | t, idx, c :: cs => loadTreeAux (t.set idx c) (idx + 1) cs

private lemma loadTreeAux_all {α : Type} {P : α → Prop} :
    ∀ (cs : List α) (t : OTree α) (idx : Nat),
      t.All P → (∀ c ∈ cs, P c) → (loadTreeAux t idx cs).All P
  | [], _t, _, ht, _ => ht
  | c :: cs, t, idx, ht, hcs =>
    loadTreeAux_all cs (t.set idx c) (idx + 1)
      (t.set_all ht idx c (hcs c List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))

private def loadTree (depth : Nat) (cs : List (Nat × Nat)) : Option (OTree (Nat × Nat)) :=
  match cs with
  | [] => none
  | c0 :: _ => some (loadTreeAux (OTree.mkD c0 depth) 0 cs)

private lemma loadTree_all {P : (Nat × Nat) → Prop} {depth : Nat} {cs : List (Nat × Nat)}
    {t : OTree (Nat × Nat)} (hcs : ∀ c ∈ cs, P c) (hload : loadTree depth cs = some t) :
    t.All P := by
  cases cs with
  | nil => simp [loadTree] at hload
  | cons c0 rest =>
    simp only [loadTree, Option.some.injEq] at hload
    subst hload
    exact loadTreeAux_all (c0 :: rest) (OTree.mkD c0 depth) 0
      (OTree.all_mkD (hcs c0 List.mem_cons_self) depth) hcs

private def runChain (radix perChunkM1 : Nat) (t : OTree (Nat × Nat))
    (cur rem : Nat) (chunks : List Nat) (p n : Nat) : Nat → ((Nat × Nat) × Nat × Nat × List Nat)
  | 0 => ((p, n), cur, rem, chunks)
  | f + 1 =>
    match rem with
    | 0 =>
      match chunks with
      | [] => ((p, n), 0, 0, [])
      | w :: ws =>
        match Nat.mod w radix with
        | 0 => ((p, n), Nat.div w radix, perChunkM1, ws)
        | sl + 1 =>
          let q := t.get sl
          let r := resStep p n q.1 q.2
          runChain radix perChunkM1 t (Nat.div w radix) perChunkM1 ws r.1 r.2 f
    | r' + 1 =>
      match Nat.mod cur radix with
      | 0 => ((p, n), Nat.div cur radix, r', chunks)
      | sl + 1 =>
        let q := t.get sl
        let r := resStep p n q.1 q.2
        runChain radix perChunkM1 t (Nat.div cur radix) r' chunks r.1 r.2 f

private lemma runChain_sound {a : Nat → Bool} {radix perChunkM1 : Nat}
    {t : OTree (Nat × Nat)} (ht : t.All (validCl a)) :
    ∀ fuel cur rem chunks p n, validCl a (p, n) →
      validCl a (runChain radix perChunkM1 t cur rem chunks p n fuel).1
  | 0, _, _, _, _, _, hacc => hacc
  | f + 1, cur, rem, chunks, p, n, hacc => by
    unfold runChain
    cases rem with
    | zero =>
      cases chunks with
      | nil => exact hacc
      | cons w ws =>
        dsimp only
        cases htok : Nat.mod w radix with
        | zero => exact hacc
        | succ sl =>
          exact runChain_sound ht f _ _ _ _ _ (resStep_sound hacc (t.get_all ht sl))
    | succ r' =>
      dsimp only
      cases htok : Nat.mod cur radix with
      | zero => exact hacc
      | succ sl =>
        exact runChain_sound ht f _ _ _ _ _ (resStep_sound hacc (t.get_all ht sl))

private def runSteps (radix perChunkM1 : Nat) (t : OTree (Nat × Nat))
    (cur rem : Nat) (chunks : List Nat) (steps chainFuel : Nat) : Bool :=
  match steps with
  | 0 => false
  | s + 1 =>
    let (dstTok, cur1, rem1, ch1) :=
      match rem with
      | 0 => match chunks with | [] => (0, 0, 0, []) | w :: ws => (Nat.mod w radix, Nat.div w radix, perChunkM1, ws)
      | r' + 1 => (Nat.mod cur radix, Nat.div cur radix, r', chunks)
    match dstTok with
    | 0 => false
    | dst + 1 =>
      let (firstTok, cur2, rem2, ch2) :=
        match rem1 with
        | 0 => match ch1 with | [] => (0, 0, 0, []) | w :: ws => (Nat.mod w radix, Nat.div w radix, perChunkM1, ws)
        | r' + 1 => (Nat.mod cur1 radix, Nat.div cur1 radix, r', ch1)
      match firstTok with
      | 0 => false
      | h0 + 1 =>
        let q0 := t.get h0
        let res := runChain radix perChunkM1 t cur2 rem2 ch2 q0.1 q0.2 chainFuel
        let (p, n) := res.1
        match Nat.beq p 0, Nat.beq n 0 with
        | true, true => true
        | _, _ =>
          let (cur3, rem3, ch3) := res.2
          runSteps radix perChunkM1 (t.set dst (p, n)) cur3 rem3 ch3 s chainFuel

private theorem runSteps_sound {a : Nat → Bool} {radix perChunkM1 : Nat} :
    ∀ steps t cur rem chunks cf, t.All (validCl a) →
      runSteps radix perChunkM1 t cur rem chunks steps cf = true → False
  | 0, _, _, _, _, _, _, h => by simp [runSteps] at h
  | s + 1, t, cur, rem, chunks, cf, ht, h => by
    unfold runSteps at h
    dsimp only at h
    generalize hst1 : (match rem with
      | 0 => match chunks with | [] => (0, 0, 0, []) | w :: ws => (Nat.mod w radix, Nat.div w radix, perChunkM1, ws)
      | r' + 1 => (Nat.mod cur radix, Nat.div cur radix, r', chunks)) = p1 at h
    rcases p1 with ⟨dstTok, cur1, rem1, ch1⟩
    cases dstTok with
    | zero => cases h
    | succ dst =>
      dsimp only at h
      generalize hst2 : (match rem1 with
        | 0 => match ch1 with | [] => (0, 0, 0, []) | w :: ws => (Nat.mod w radix, Nat.div w radix, perChunkM1, ws)
        | r' + 1 => (Nat.mod cur1 radix, Nat.div cur1 radix, r', ch1)) = p2 at h
      rcases p2 with ⟨firstTok, cur2, rem2, ch2⟩
      cases firstTok with
      | zero => cases h
      | succ h0 =>
        dsimp only at h
        have hcl : validCl a (runChain radix perChunkM1 t cur2 rem2 ch2 (t.get h0).1 (t.get h0).2 cf).1 :=
          runChain_sound ht cf cur2 rem2 ch2 (t.get h0).1 (t.get h0).2 (t.get_all ht h0)
        generalize hres : runChain radix perChunkM1 t cur2 rem2 ch2 (t.get h0).1 (t.get h0).2 cf = res at h hcl
        rcases res with ⟨⟨p, n⟩, cur3, rem3, ch3⟩
        dsimp only at h hcl
        cases hb1 : Nat.beq p 0 <;> cases hb2 : Nat.beq n 0
        · rw [hb1, hb2] at h; exact runSteps_sound s _ cur3 rem3 ch3 cf (t.set_all ht dst (p, n) hcl) h
        · rw [hb1, hb2] at h; exact runSteps_sound s _ cur3 rem3 ch3 cf (t.set_all ht dst (p, n) hcl) h
        · rw [hb1, hb2] at h; exact runSteps_sound s _ cur3 rem3 ch3 cf (t.set_all ht dst (p, n) hcl) h
        · have hc1 : p = 0 := Nat.eq_of_beq_eq_true hb1
          have hc2 : n = 0 := Nat.eq_of_beq_eq_true hb2
          obtain ⟨v, hv⟩ := hcl.2
          rw [hc1, hc2] at hv
          simp at hv

private def checkRef (depth _tokBits tokMask perChunkM1 steps chainFuel fMask : Nat)
    (F : List (Nat × Nat)) (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask fMask F) with
  | none => false
  | some t => runSteps (Nat.add tokMask 1) perChunkM1 t 0 0 chunks steps chainFuel

private theorem checkRef_sound {depth _tokBits tokMask perChunkM1 steps chainFuel fMask : Nat}
    {F : List (Nat × Nat)} {chunks : List Nat}
    (h : checkRef depth _tokBits tokMask perChunkM1 steps chainFuel fMask F chunks = true)
    (a : Nat → Bool) (hF : ∀ cl ∈ F, validCl a cl) : False := by
  unfold checkRef at h
  cases hload : loadTree depth (filterMask fMask F) with
  | none => rw [hload] at h; cases h
  | some t =>
    rw [hload] at h
    exact runSteps_sound steps t 0 0 chunks chainFuel
      (loadTree_all (fun cl hcl => hF cl (mem_filterMask hcl)) hload) h

private lemma testBit_bit_local (v : Nat) : (Nat.shiftLeft 1 v).testBit v = true := by
  change (1 <<< v).testBit v = true
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  simp

private lemma validCl_pos_unit (a : Nat → Bool) (v : Nat) (hv : a v = true) :
    validCl a (Nat.shiftLeft 1 v, 0) :=
  ⟨Nat.and_zero _, v, Or.inl ⟨testBit_bit_local v, hv⟩⟩

private lemma validCl_neg_unit (a : Nat → Bool) (v : Nat) (hv : a v = false) :
    validCl a (0, Nat.shiftLeft 1 v) :=
  ⟨Nat.zero_and _, v, Or.inr ⟨testBit_bit_local v, hv⟩⟩

private lemma split_var {F : List (Nat × Nat)} {a : Nat → Bool} (v : Nat)
    (hT : (∀ cl ∈ (Nat.shiftLeft 1 v, 0) :: F, validCl a cl) → False)
    (hF : (∀ cl ∈ (0, Nat.shiftLeft 1 v) :: F, validCl a cl) → False)
    (h : ∀ cl ∈ F, validCl a cl) : False := by
  cases hav : a v with
  | true =>
    exact hT (fun cl hcl => by
      rcases List.mem_cons.mp hcl with rfl | hmem
      · exact validCl_pos_unit a v hav
      · exact h cl hmem)
  | false =>
    exact hF (fun cl hcl => by
      rcases List.mem_cons.mp hcl with rfl | hmem
      · exact validCl_neg_unit a v hav
      · exact h cl hmem)

private def eqCl : List (Nat × Nat) → List (Nat × Nat) → Bool
  | [], [] => true
  | (p1, n1) :: r1, (p2, n2) :: r2 =>
    match Nat.beq p1 p2 with
    | false => false
    | true =>
      match Nat.beq n1 n2 with
      | false => false
      | true => eqCl r1 r2
  | _, _ => false

private theorem eqCl_sound : ∀ (l1 l2 : List (Nat × Nat)), eqCl l1 l2 = true → l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [eqCl] at h
  | _ :: _, [], h => by simp [eqCl] at h
  | (p1, n1) :: r1, (p2, n2) :: r2, h => by
    unfold eqCl at h
    cases hp : Nat.beq p1 p2 with
    | false => rw [hp] at h; cases h
    | true =>
      rw [hp] at h
      dsimp only at h
      cases hn : Nat.beq n1 n2 with
      | false => rw [hn] at h; cases h
      | true =>
        rw [hn] at h
        dsimp only at h
        rw [Nat.eq_of_beq_eq_true hp, Nat.eq_of_beq_eq_true hn, eqCl_sound r1 r2 h]

private theorem refute_base_cube {F1 F2 C1 C2 : List (Nat × Nat)} {a : Nat → Bool}
    (heqF : eqCl F1 F2 = true) (heqC : eqCl C1 C2 = true)
    (href : (∀ cl ∈ C2 ++ F2, validCl a cl) → False)
    (hF : ∀ cl ∈ F1, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false))
    (hC : ∀ cl ∈ C1, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) : False := by
  have h1 : F1 = F2 := eqCl_sound F1 F2 heqF
  have h2 : C1 = C2 := eqCl_sound C1 C2 heqC
  subst h1
  subst h2
  apply href
  intro cl hcl
  rcases List.mem_append.mp hcl with hc | hf
  · exact hC cl hc
  · exact hF cl hf

private def g16Mask : Nat := 0xacb96354eb266b51b2b6553699403b
private def edgeBit (mask i j : Nat) : Bool := mask.testBit (j * (j - 1) / 2 + i)
private def bit (v : Nat) : Nat := Nat.shiftLeft 1 v
private def cliquesAux (mask : Nat) (c : Bool) : Nat → Nat → Nat → List Nat → List (List Nat)
  | 0, _, _, acc => [acc.reverse]
  | _ + 1, 0, _, _ => []
  | k + 1, rem + 1, start, acc =>
    let withStart :=
      if acc.all (fun prev => edgeBit mask prev start == c) then
        cliquesAux mask c k rem (start + 1) (start :: acc)
      else []
    withStart ++ cliquesAux mask c (k + 1) rem (start + 1) acc
private def rowBits (i : Nat) : List Nat → Nat
  | [] => 0
  | j :: js => Nat.lor (bit (i * 16 + j)) (rowBits i js)
private def crossBits : List Nat → List Nat → Nat
  | [], _ => 0
  | i :: is, T => Nat.lor (rowBits i T) (crossBits is T)
private def ramseyColorClauses (n mask : Nat) (c : Bool) (sizes : List (Nat × Nat)) : List (Nat × Nat) :=
  sizes.flatMap fun (sl, tl) =>
    let ss := cliquesAux mask c sl n 0 []
    let ts := cliquesAux g16Mask c tl 16 0 []
    ss.flatMap fun S =>
      ts.map fun T =>
        let bits := crossBits S T
        if c then (0, bits) else (bits, 0)
private def ramseyClauses (n mask : Nat) : List (Nat × Nat) :=
  ramseyColorClauses n mask true [(1, 3), (2, 2), (3, 1)] ++
  ramseyColorClauses n mask false [(1, 4), (2, 3), (3, 2), (4, 1)]
private def colOrderNat (n : Nat) : List (Nat × Nat) :=
  (List.range 16).flatMap (fun j => (List.range n).map (fun i => (i, j)))
private def getAt (p : List Nat) (i : Nat) : Nat := p.getD i 0
private def diffPairsAux (al ag : List Nat) : List (Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (i, j) :: rest, d =>
    match d with
    | 0 => []
    | d' + 1 =>
      let u := i * 16 + j
      let v := getAt al i * 16 + getAt ag j
      if u == v then diffPairsAux al ag rest (d' + 1)
      else (u, v) :: diffPairsAux al ag rest d'
private def symChainClauses : Option Nat → List (Nat × Nat) → Nat → List (Nat × Nat) × Nat
  | _, [], nv => ([], nv)
  | prev, (u, v) :: rest, nv =>
    let pneg := match prev with | none => 0 | some e => bit e
    let cIneq := (bit u, Nat.lor pneg (bit v))
    match rest with
    | [] => ([cIneq], nv)
    | _ :: _ =>
      let e := nv
      let cEq1 := (bit e, Nat.lor (Nat.lor pneg (bit u)) (bit v))
      let cEq2 := (Nat.lor (Nat.lor (bit u) (bit v)) (bit e), pneg)
      let (more, nv') := symChainClauses (some e) rest (nv + 1)
      (cIneq :: cEq1 :: cEq2 :: more, nv')
private def symClausesAux (n : Nat) (autsL autsG : List (List Nat)) :
    List (Nat × Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (ai, gi, d) :: specs, nv =>
    let al := autsL.getD ai []
    let ag := autsG.getD gi []
    let pairs := diffPairsAux al ag (colOrderNat n) d
    let (cls, nv') := symChainClauses none pairs nv
    cls ++ symClausesAux n autsL autsG specs nv'

private def autsL_g : List (List Nat) := [[0,1,2,3,4,5,6]]
private def autsG_g : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15], [0,2,1,3,4,5,7,6,10,11,8,9,15,14,13,12], [3,1,2,0,5,4,6,7,14,15,13,12,11,10,8,9], [3,2,1,0,5,4,7,6,13,12,14,15,9,8,10,11], [4,6,7,5,0,3,1,2,8,12,10,15,9,13,14,11], [4,7,6,5,0,3,2,1,10,15,8,12,11,14,13,9], [5,6,7,4,3,0,1,2,14,11,13,9,15,10,8,12], [5,7,6,4,3,0,2,1,13,9,14,11,12,8,10,15]]
private def specs_g : List (Nat × Nat × Nat) := [(0,1,12), (0,2,12), (0,3,12), (0,4,12), (0,5,12), (0,6,12), (0,7,12)]
private def localBaseF : List (Nat × Nat) :=
  ramseyClauses 7 433344 ++ symClausesAux 7 autsL_g autsG_g specs_g (7 * 16)
private def localCube : List (Nat × Nat) := [(0, 2 ^ 2), (0, 2 ^ 11), (0, 2 ^ 8), (0, 2 ^ 3), (2 ^ 1, 0), (2 ^ 0, 0)]
private def F_0 : List (Nat × Nat) := localCube ++ localBaseF


private def ch_0_0 : List Nat := [
0x4dc8800001008030108d2248b5bc8600001008030108c2208a5bc850000100c0401484214865ec84,
0x6dc6c22000225841c87661e2308c4c6588a0003da7d87a787a1c950224006cd4e53c76021840f442,
0x6d4880008b6dc8a231b51c87661d520213a4d034234002086e5508c0006c1a5b522c0062c88229b9,
0x80002208d22ea74e5330e48d0004809657a9c006ce89538370ec76629b51f48d000882354e1e082,
0xa787a545875480d08808522a8000721d987548220213a09400a7c3fa7a8c5d40c090000802409543,
0xa9c7688c88001b387d4e0dc7695db51f6a900295a5a97a61b3635820808a62c256d58420a9f0fd54,
0x202a089482280022295aa296a5e986cd8d20077081546d48a2098b220002208d082a91c08b6d5b9,
0x6248d00295a5a97a61b39548a1dd8209c2b6808a001b56129f2269e62d50544822007a0355260987,
0x98429a32a933cd234dd8228009a266376a9001b56108c2258baa0006ce89538766d5842087d22433,
0x12659669961c06e0b29f6329e1dd5023400229722348b6dea81c8761dd545486e041ba5d17528a91,
0x54a9503008a598212c2a10d48228002208a0808d6ce55a5837a56575387d1d9b52200022db795c29,
0x34dd577104ab80099e6540aad000cf348d3762ac000801eaaa660410f188aac001243760aaa0014e,
0x1d54ea5696635820aeaf001b595a9fa79505d551aadb79607d1014e88e950382ca5a2a20d83ab4cf,
0xa608b236a795c37a5d33a548d002aeabc721d8775495453809aae958ca960b982ab8006e5b79607d,
0x6dea8a84681d9541bab0a79742609572eb10029fa82b000257964470a623ab800a5a97a5c00082ae,
0x90766d5842088962c2400154538801ea9554a96025825d17509098032326a68c09c4788c240008b,
0xc0270958dad4002243c0fd9852022ad0006d5b9a8472ac29e5d098255cbacc001d07d6d6b2001b7,
0x34c66755dc62d04ad800a8475ac182a79745d4982540c5d808ad6600ac4112935ad4001e987ad232,
0x92b25514ea5696ad584a7e9e5d175546472609503176022b62007a60987ad02400260106ad608cf,
0x22a9563696228006d5b29588ea7e9e541752006e96aaa10c4b0b9420314e1f4826248800088236b1,
0x1d8721deb055152a79752346e5388aa5632a582e60888001ba964a12396ca1eac98e683e08d0014e,
0x22a981ba97acdba236955c8a123822051a9a1d450b48d0014ea5696608270c18d0948a00020222a1,
0xac400aa0682307661dba5483c2848e6be91a1eac98e683e2a800184a84761c877ac15454987a7a32,
0x200c0383c0c867699a0608972543fa45be522ac238226342d8aab17c5f47d4c22280043cf8359e3,
0x54088002a8229b56c951540822387a54987ab0329958240503765f53448a000761c88a5494e61e88,
0x91d501986e62db30f44225c956aab6136960e29552d4f05889000882369f2269e62d745d48a20077,
0x25c95a46606a88a234cf34ddc805044040099df14088d00110345d4768b9228006129fa79745d551,
0x1102988889001b32289725691aa0cf34ddc808abad00099df1309f523a8798cf7aa0000f5871a1b3,
0x612a11a2b061e9e118445150100089a84791d6b062e9e5d175406320843165a58ad0681b87061d8a,
0xa5ab4a56b253ab60008c1b87062eb5612a11a2b061e9e11a3263030ad400a7c3da798754068ad400,
0x2b6a7c3d10e9e609745d696256956a94e1f482ad2b4001846a6a1136b0a79745d6320c18c60883,
0x53ab2ad40020c79632b400089ad5b325e91982b462c832094ea540fa5968608410ac4a4e93504c89,
0x20c8253a230382c8aab500183a5837a558953ab2ad80095996a86b0a7a320b82fad183a5836a5589,
0xab55133cd37567740ab8000832094ea56966342c0aeb46318519a9f91e9eadc00ad69f1029e5d6b6,
0x55a44239ab22aa833cd4a6dd4ae800ae4d1359d4321e33de7799cd3ae800aa0cf34ddc80504ae400,
0x99e633deb9002777dcf7af00055a44239ab22aa833cd4a6dd4aec0053a23a5696a5d82a6475a6aba,
0x33cd4771d4768baae000344e2751da2e6bb00295a5a9763699a6abbae4d1228d666dd423904af0d3,
0xae800aa2b93f0ab7f2ba001dc750fa7e9fc2dab90029f0f0411029e5d175256b8ae87dae54faeea8,
0x5f2b7001b325eb5adeb895996a844dac197a78965d6320baba33cd1aa2b5002ba229101d5d4608fe,
0xadeb8a7975540161a16454ebaaa0d3351dc09000388dd76aba0029fa8256a86b8000cf99ea8340d1,
0xf0411014766c152848e5b0890004d1318a0dc294cc8800024221b922420962b522c8c1b87055408,
0x460b0314dda1102bd002b56258a136b7000470a4364ceb500020224886243711c294cc8800196,
0x5cec10029e3629f7e9a13c6c0002b82269e22400af6be52c4a1114d5041108489afc000984065abe,
0x1c6986ddda55697aa00805a95592b7afd8922420b0174b05a90f0404dc2c3d94b79cf3b0800260a0,
0x1b8c374db353e9ba569aa5e99b0c00b09b37529ba6a99a5e955387d6ddda25cba2de01b08001b46f,
0x2acf57f255256c2001b9b0ac3aa1f16dcc31f87f22d4e74db3a569ba5e9aa66a8000d42a5557e881,
0x19081919c1261c100296a5e9860ec3ae18da782b608641de47b100008426a21431904a60ac3000a9,
0x6a596a2813706c55c973938a028979b01f47c4d9ad800260975e6c07c666362c5000d4b01dab0000,
0x53808ac876adac6ae256a783c10440542475048119431632c70002108c26506c6002b662583ad433,
0x366c0002a8b1295b1c6d1bc7155155adc76059506d964a7a9fae020b01a97d1f1264d95caa80014f,
0x6a54eb04766dec40006d1bc71a61545569705a95592b76bec05d150b04766dec0002c0b15f47c572,
0x60ec500174b1583b12961fa9553ac40002109a8850da68c8640e04360ac50018960e960cc36a568a,
0x95877b000053ab21dab791c65b0000082c0b129ea7ea0a86c553d4e022b2b1ab6ad800a5409a5ac6,
0xad800aa2b6962b866a9e5d2c01bd5454076aa000b0295a5a9765183a669aa6dd4b09f47c4c2411d3,
0xb1ac0b08f18de88195856d83a25a3160e95a6297aa0007d1f1366c2001fa7fcd9b00007d1f17d4c2,
0xa5ac6549821e9b3258995dda90382d5a22304c1211d485284ab1000aa1755f29e0429fa82b85dea1,
0x3ecb368201266c80014aa38081e952b1c00a7a9fa82b8a84206d48c20c82615b65514e2069502809,
0x775d92e2c8001b5a295020c82205b65a182104430fec7b21d37769b2e29a765b31eac9000e040dff,
0xb48ea1ecb002ca5a2cb7d1f12f8e0766cb000d23c5d97fce0b2c0020c679a26f3c6ca00168b21d3,
0x8427b2a8788d3a2384a6d1bbb1c9911dafb28008da32106cc002cba2232194410fec8a51a6695bb,
0x96c2daa00009c2e636cab2800208786d6cd002950300ea5a97a66c91e4781cd8255152022cb5eacc,
0xac62aac400aa2c45d6cd550811bd4ea540c03a96a5d82a66c91cd52b2a888cacc19441b2ec86998d,
0x835183b92a4761cac400a10e83b9258621599cab3b8009f51da12133a20d0012d4991e8352d0002d,
0x1944110c3f40d68695a069942380952610a12eb1a1d8d88c8e0890f6ea3378c082b4b24edd63912d,
0x380e47e4986bc4743d8678cae7f88e6e92d4aa843b8e88361830e1b0012a4a11d86d2a002888cacc,
0x11d0b001b5a288340e65758f42c9e386c001cd520213b4e84a42c2286e6b7a09843daf42c0019568,
0x550811bd4ea54d60300ea59d360ab109c300b8fba1d8d88e1b1cd0b5497a0208e4e9b412898b1daf,
0x9ac00aed5553c81a5696609830c0438ca6b001542046f53a95a598260c3010e3286c00b12cd5d175,
0x758d83024977464b1c00324fd79df93ccd9996c7001db768c9ac4005d61baca6b1bc7155416ae964,
0x369da750b942c00368d4994da0006d1bc71a61b661697a56b7685a90a099889725cca0ac4ae2e6c7,
0x555e7368da002c5779832e4fe7cda923897705b470400aa10b9ae9ea7ea0ae2a1082c7b154e53eb2,
0x998d82de1b778761bd50368001f88b539c1000d1290a65d57c98e9e040d0a7ea0ae2c6a84207046f,
0x33cdab12cd5d5543446f7d2b6538d028c0c98d7a23824000da7c5f4ad8d028d7c98c8e5e80c705b7,
0x7d69a2c29b77a1b0009b270947210b000cf7d268340825f154538810317a26c9c251c8368000910b,
0x9ae9ba69b31e95202d68b110d3823669c3086c00765e2312c4000b12c1e2aa00074dde2c26b001b4,
0x75aca001e3b2027636233d2c9001a56982a11e23b2000681a70c2c7001f49a08220d542058286c9e,
0xc22c0c7436ca6d1ba2529a20a9bb26ca0009e272c724e9aa6ec91e07e209e56dc7a70e73194c4,
0x6d2cc000641fc811e55d5400ab2c0060aca74e9ba69b36d09eb1c2b128414d6220247a76621416ca,
0x91a1b00295a5a97a661bb2d82b29ff2a4a8812cc5ec9d282035e4d574cfb422356944a3540028898,
0x75a21400b11e9d3794c7b38006158a0ceca0002b128414e622638261e93a02221114f26167319493,
0x651edc370c006e2ca2643b0e9afb28005ca8991865b28350e99a6983009cf16b9ff0fe2036410,
0x74e1f0b10e889ff3ccad7961f001af69acc3c68d7fcf32c5e587c0086ece24dc3b2a1f0a8276961b,
0x966b5354006e89e2721b60a1f195c39189386c00630350ec3a622591e950a7a9fa82a2a8ea475900,
0x5408224c94a79b9931c3a7cdd6166d76cfd36800368d5538781f8826e66886c6491a889bc943c657,
0x6a9af116ce000350e9aa9b4006098c0d43a6aa1f00257964290d98d86c001907f206cb56246a215d,
0x5ec9d8010e310c231d9a699e53c4211e9fb69dae42035622d100020aaa57b4000775d676cc0b3c00,
0x20c6591a499300c930006158c6283fb480070db8b3cbc2c8c974ed16158c6283fb4400446ceb3099,
0xb42d126893932cfb48bc2c8c9445d38010e308c76bd9a699e5b30f10847a7f5a76b9080d58893000,
0x9307e5514e1ea9554a9602582b46d3b2198085ae2689d279cd930000ac41882d30002a0fe20b4400,
0xa5a9760a99a6a9b74ed5b46d3b24da0000902976b5400b2198b24f12c0af7fac90009c251b4b5000,
0x5e1b46e8082093b5514e7340da547a5ea9799cd0a666ba6a9b9300033cdab524c6e5b32089353a95,
0x26c7b4ed70024c0ac4a106d34e58eb54265393a1f8820228caa577b5800695980842e09dae2749e,
0x2661f87f53a95a5982b5ed6b56d1b58002b8b977ad80009a24db3990b99987e5514e1ea9554a96,
0xb1ed60002b128414d6da002c8930300b8274e93b88d8d0880d11daa5e6ccb640026c94b5173b2ed7,
0xac152a78d2b69d9b20fb09e23634f4798b02bdfe79800b6266b587ea8473ac152a7808b6ad926893,
0x36aaa0fd8479800695ae0c0da000d5b5de6538781f8dab626635400a56cba5982b58cf36aa11cc78,
0x5429eb6c001ec677124624ed9002d67982b1058e61020b5c002006654288a782ea7d84b58006e89e,
0x24d8495420b640053878209b9b5ed9b6c8019950a229ea7d846142fb5c006098c0d43b621841ea9f,
0x3c0d6e5b35e48220c98b72dd9804088e2a0a066000200be588a840b7400611850bedc0029eb569f,
0xb6ac809d3563422b24001043f10dae2689e931b46e8cfa6882a6dd3b264c0007919a88b655054480,
0x54296a7995a7c2061066002d7a5696a5e9919982932c9082aa635980ac6600184a84731e2b061e9e,
0x27579748986340026c94b51b35cc772029554296b1655354003546626c9c252d46cd731e6d620295,
0x1b96dc7db58001dc756dec90018310c426098d1dc756de4c0015020480545b96ddb31f54ea400d,
0x70c001f87d611e60802b639e60029fa7a4ca58320ce955394f022d61d9502007a62221b4c276964c,
0x1e6b418470eb761435b5eca699af6d028b309e885ce1ead70002b12a218887ab5c0070c6524e46,
0x3fadd002d0611c3add850d546622bb1e9ceb326d24d72b76647d100342cf5180033cd4b3dd4402dd,
0x5394f02013b5e92279461f87d612db0807b63a5954ede9a0fe3e1de5180033cd3a91d5b78009a264,
0x77800a7aa0a8aa35198360830a21de195851344668da624ec39554600184b66d0539e677800a5a95,
0x53c08b5d880d434615450597724e461958454420b407d966dd33cd434ddc5180060d820c2d3b45a5,
0x70d84b0c000ac300a9a57980051aa11dab053a9ea569660d82b6830b2146001465407a77a96a554e,
0x80370ed9995d851f47b96553b7add24c9972ec800183b198e95493b55e65104c66a590b07d616a7,
0x7498d00146b2480551505569e04c08a82a2a8ec3a5a95b207e191c3919856e0932643b9b54600184,
0x519b76ced624d4ea56d5a5983636c9abd82099e688c66001de8807f635e65444c0980d66d79278a2,
0xac1b7a7876551521bc6e022ae6e8202798708c220963c289cb6c0930b03c5c945050d5000663564c,
0x6382d0b19a70c0061020a9d8e95c290de594f470b718d0006f1b9840825995eb551800a86c91a468,
0x266ce9300079a66360de375df782042c5e6000cf350d33cea475a05794b1798000b4280b1a677800,
0x759e52c8b17fca93c6008c500b0c0099aaf340d9759df2c6c3001f47bcb9abc00438d9782ae00093,
0x1c5856e1c3081de88822b0c932664c9b6b513534a30084e1775e1e627546001725cc9db0ccf3cea4,
0x1f3abec30029e042a054ea2a8ede9a0f877cd97ceaf7980024c9972d8d001465429ea82a2a8d8d,
0x616b51ad99635725cc9d7995054480b20cf34dd5760be2acb680146002683e1dfb0cd0308be766c8,
0x77c000c83c0f5a779800308be765c3000cf34dd5760be2acb68018e001461b06d6e5840818e70e59,
0x5e415b21880c83c0f5446b83e35400b6ad136ac80017263ac3341c377cb0764db79988886da0a8da,
0x668201980009066a6297a54d526c945cc24000d551a9fa79501bc6e1a9516e4806e89e77c9372c98,
0x1ee8954d8e0e2c2888fe440f8791af0005a16d545180091e8a5405679858729861b87d538d5001af,
0x729bd239af1b94ea245c7488093812a28d50ccd5001545405c1f69e041d2a7d8408196ad6b762470,
0x171bcb148e651950ac4a888d500182b1eda1044a02984aa82e509df001c071c576bc005c9732809b,
0x3c7b54d4700234b702f1ed536380fb0d493644442621794f76f00035695a5a97a61af77c8055150,
0x4b11f83a0c45d1f00295a59df201545405ca780902ac55569f5e99404d846f049121471104552d85,
0x27c9e11a47c00a31491f4163868f47d173a0ed85117001bc45e0f81e0c329170020a8391a6f000,
0x32cec83a144b20e002179f92c2ccfa841f0690a284000324b447dbc46a809f8cb6f0009ee7932dbc,
0x3fdd445cde6f0cb9e11f39ceb2ce1183dd34accb0020e9e4cb3b20a3a12c850cb000e73a8eb46a10,
0x6114570dd508037058ff661d3414e0319d75847d32c00a7a9f6103b0dc396147b54d8eb0cd9341d5,
0x9f9da484ec001d6851243ac006bd475ca8953a461714f020cb54151b20582018e622c3798350d0d0,
0x4867939d1a3b27e85cb3491dd758803655051c00769176f14700189769db1ed8675d0645c002d1bc,
0x47ce7468b38460c4addd1ed2c765c3850edb218879905611980812b001d52f8d9761501616100147,
0x6f0586f000a7812a7d840dc491214483800542c82018879984080371219a51105381d96f00051e78,
0x9e26f328c8a050c002078320f32a0c002799f8e732a1783d2c85c00485249e61739e10002b583950,
0x70de6759848802077998111054f94575dd93e814380c75485c8421749e0c4b1298750c510ff4ae7c,
0x3fd9549c00364ed85117001bc43010365d61ed52171178420c3a12c3b61443000542c81606e20188,
0x49cff2ee310b92b0011f2ccfa7c231288398d527000bb3fd278c4a23e9fd2ec00611877992900020,
0xff2ee310b8bb001d27448c83c004add676cd91b150b21d1718584a5272ed2b000701add171929,
0x4a67e080fa85cfa00070841c674057a00007598540a34002888c4570ec370e5d0661438404061617,
0xa7e9e542c81606e631d72020f7185749cec4851a9e50c0010c4ae80759db3646c4855071a791611a,
0x6169f10440a798c53550544800560f5e4a285c003e8c42f50c4300061129a7c58a79504ac0044985,
0x8d00054151b20de5e4a274480621d9416170010c41cba319987c21775a343650277a204300038512,
0x40d9a7ea054ea237979a30a2745caa8ea53ae0c3a12c45ceb0012149234824e7a98eb3ac003a117,
0x51d219be799f8c939cca85917000c6379f076579524a2425d1794803e8003e9072e8c6661f085e9e,
0x19cc67c217040d954cfa19c0075d2145e799f86739cca9be16324670027847e7c9bcca3268149000,
0x3ace1310b12d0bd4492419dc615dd0484ca41cc6661f085c10365533e867000ec9e51a328006f198,
0x34cb154410365537586b2c4007e6002a4eb000d344951a7810a7d536146b2c400b0cd05850c1c06b,
0x349dc5487832c00354cba6297a55724ac2019ccf2c4eb3b1d52ddfe80ca919c002a0ba7f8ec00161,
0x6bc771d94ea569660ac7b68fa000cf32cd32a0ac54c08349561e0577a4cb000681c9af35400760ab,
0xb1da63f90100262654fe46800340db761170020f281d0714574300061e61798fe8e8234059440400,
0xa5e955c973430771d9545486e020145a901340db45dd975cc619c00b0def7d08e281010811ab682e,
0x3e8002e8bd7c89f72dc4730a02ec572898762d740f69e612a0a84d500067a86b0a78d532cfaa6069,
0xa2ca241574a7a0ea7d986102046800a8469ac29e5d0fa36cc4549f21d89f745cc28901001d975cc6,
0x5e5743781054d01001c335501709ca15ca0469d93e8c62cdfb47c9f485f2328d5000db311f227dcc,
0x5d0a246800308b37c9fb27cb30029e3669f7598484127468002f4b447d0175cca484ca000c67c0a2,
0x75dd12e8a0404b3001c272857280ca47cb32e9012cc0075cb32ed1a2cc0061d8b6103d47c00469f0,
0xd52ccbe36cc47c95227c5c72e8b281052ed1f0819866ab52cc001a47797a5fad4bb000b31a477,
0xd02cccb2c5c247c572c4002cd1776161548be312a11d9f2ac1d127e9e2828b5d105288bb730b3,
0x7beaf7d29e280bc5d5cb3449f75df22d8b1001c272857282c333cb3761d5770bf2ec003b0a87e4b3,
0x47e9e0829f658d5000a0198caa7a9f659a9080ca0017505964afc8862cca000b12eea132c69ac2c3,
0x5c973274b11b86c1c08c556b702153328d5a84cbac2c3a78d05d416592ba7c4be761d7378b100150,
0x8c3d658d50017253a893405c1d14f022bb54df1ad8be289d875cdea32b541c336a4ca00298a5e95,
0x4e6237c4762fa5c761d71110761d01000d561c2066996409f1359d4325f227e8b36d1775d073b000,
0x32965e8d01d47915d82a21c0b68270b830650251d40060d011d582b6830680750028c3b0470a48a,
0x41cae619e31f51a0029eb569f27d9665c4d4040015c5c91d52024ca002a132eb0b0e9e5d17532a95,
0xb680caac3c6557a289d1468cf34d619dd01002c3408d0585f135dd4320c9441f227e8b68cdb3f1fb,
0xa2d770f0166594b131891f4bb34161414ff9cdd43887500295a58ca60d1f08194405745d5505468a,
0xdc3b0e586624323544c65d4b27c165dcbb00075405725cd4ea245c47d4f080370ec39021986649f,
0x35d01000f7409ee3fc005cd4ea263f2805c2394f020bba84cb1d2b0ada9eaed752ec007291f1f420,
0x61d8208077651952888ea1cff7be7735d1a0015354ac61d994b69952888ea1dbe7789f8ecff7be77,
0x3c9f52e8b1111a002a132eb0a79745d40e404085591a8c8300c4218ed9527ca2239be404000f443,
0x54982024270b830b682565025001834051f0819446a9f10e9e65640239010028a658091344c54d97,
0xa5409a587560cbb0802361c2500194656da2ec0015c5c93475000752ee95a590115c5c32879a21c0,
0x468003e0e23f9e4468001a07460d890dd010009a2757832800082c662cb1000b10949a2749e5cd78,
0xa7a9f6591a60e981ae97b72958c51a002960dc390ee956262265d855c87d27c6b1ed7746a719d8d9,
0x49c003dd0979cd43f1f17f0be490005429e04e9f659841344c65c9f5dc1652d4d12d210018b40550,
0x52d2c3dd09409e77c4d449c007d2777fca84b00065a321344c65d4527c445d9372396c491f49dcd3,
0x52d9b0e4a223a91a3015094001344c0e14b58400771d4768ba51c00652892ec0c289270f4424ddde,
0x945816554554082c4ca46921a84681c874ac29e5d17505abb49e96a563f5859a65abeaf6da0cd4d,
0x484003546668e8baf8684debb4b124468000e4340e18716155022c665a9fa7974260956a86700067,
0x4903d8c906771da51d071c18a484003f1067f1060028b8cc68ae4d43f1f17f0be49000112334dd24,
0x49000022bb5487d484005515554008058741d9d14684d13121aecd1ae8705911a0012c48660a38d0,
0x440c83546668daaa2c4aaf8213f2ac6099b2008e7497a4907d618ec7ce7741cc80022378cae3ddfe,
0x30ec32eaca2a8b0f4ec002b67d1f1238be5ea747f0d035dd4410fc8c8ec000d14854f5580c359d4,
0x58ec001745d4982551a161cb6f86e320ec02152a2c7d1103da2a321d9064b28e51cd03200053d56,
0x804b6584d1319761496265ca1c1823b14f55556034091608003d525347d0496519c00020135dd4d,
0xad506000200e44b51048131989744441800b19775da8b0304466998ad4c8000673229ea7ea0a8584,
0x41d1051cd0291f39dde42e8ba001f47d4e041c00a606ea5dcb63695261790550661c4608c446659a,
0x260ba61c2012d82201d22749e6b19b130ba0004608c440f59a6604c0a623880741da509809e12d4d,
0x1d1995429e3b29f121843b0001ec7261550a7e9e4180055556160c8ab10653e950340903e965e979,
0x131962e80019c9424cba020cab19775d8c803058550ec8cc440d19a4f44c19c000c031419d274099,
0x252a1a8976616a31c2deaedf4416749c8de320001615588a8d021de262c65e177418167494b27442,
0x1f46eaedf4416749c8de3b0005515588a8d021de262c65dd53a2dcb0583d1f54b5144ca78d566aa0,
0x3d3e5143141c000217754d52a2c161183d52d451329e3559aa8094a86a25d984a8c48b79992658d,
0x669962510753c6e72d8d9768f260465e5991211f1a4cb468d1375d77cd05414007d2734151a002d5,
0x50dde0c14b03d4f1b9cb26497261ad6717b5e6b50565d510d50dc9e47c6943076202293b0001084c,
0x5d197a7a9f2e80019cba24c96255748d69e0c421a7d9719c002e8c83b02008d872e8003b15641539,
0x43cd678dd37a0ad3200019c571645ca21520c031084ba7108c20eb45398502c428a8670009325895,
0xad04a12d9a6c047275985d48ead8d143cd678dd37a0ad3b0001003e6699826c8e91d7532c79ad8d1,
0xa5e9841c001f46c60d4ea5a954140015c5917075921c4230835380b026948a8996f8c86154532c79,
0x5e0ca43070001cb634986657bad4482759a9768fa4c440594b4680065d96265cb41589ad437a5583,
0xa35892607d74470001072507060e960de956254e4687d1c000a6297a551a4146e1c1545558502076,
0x1c00072c972617b5d1792751a0369354c084040016154541011f4001c05841954405851ad830e437,
0x5e2331b0691159826ca07287d000ec62c70a7e9e1f501415890dd83a606ea5d55a5408ad68b6683c,
0x259a32047b71981e49b23975ad8d143cd678dd37a0ad1c00062c3b0bd83a6297a55334d04802189,
0x9d4b5158ca504020099980700007077a871f4571645c1d688921c488c2f0208c20d874ed4e116ac,
0x6246c7289766045884581adc9090001c02062c571645ca22487118755008230830894e4e80b025de,
0x66825000245182519c7024c9625574a7a9fa82a1610202e9967783b0be8815d83a6297a5534ad408,
0x66d8c1915d1f6c9270892240054185a7a9f1f400a5a9760e981c0001b47e53983a569619c000b42c,
0x240986e169280c80018c1f464a8468b255dac241a78955a49b2816c6a466054400cd44320000959a,
0x3200026c945a5050009123dbf40400240926fcec0014619c6f1c58955642adc2a02089080c80b066,
0x6a50c0018b3b0b10dc3b625991d10525dbd41c003218b080253b10167049625991a50565e40a7e9e,
0x1ec001c2953214e60e3f53c0841d4619d890a4370cd0c6dc766c8939047a1ed06b282c19c0041497,
0x1c42a0a48941c005554f1bd06002d66e5b75386c1b0004187a320000b42c09466b18980216f9149d,
0x4050c080b108c0861d5553c6a43c00095996702a430005186c41808b182532241548931fa3f95c6f,
0x3b10143c202c423021875554f1a91a000256719710d0f0010f5190641c6c021b21c87654907000ec,
0xac89adc89000683223f960952616e4926798cf74900033cd434dd4768b92de01490003fe6748400,
0x41c006c6b82569e5ad06001074151a51906705b2022a1b1ab00969e5ad2490552254768fe581bc71,
0x33cf57529b1dc00b182541d466c6b841a9e9056b320989616e0ac0d608811fc6457506000ec4050f,
0x418080240b556459016b2489143c2008c775185861c77001b1a6895261aa0b63b10d822047798121,
0x6610600020b182309808556452449d269aca402a419b12507bb58c861d861f87b001461618741800,
0x191463b1016710c0ac9465064001b12510660ac9190ec4050c190002047f191505740a190000ac2a,
0x60a442000dab18019c6700093261be1dc00972c33dd177b4d719c0019c89a5696a5e98a64771ec25,
0x662576649d1a4909118eb0e633dc7b000591715490d5226c9d021065c0775aa9502696a5cbba608f,
0x53a5b63185240809125803c408a867001b9964c80a58d66489001b1a608ca5db9966953202941569,
0x14ea5409a5a4060879224006cab81e473a7a5a5ac8f255be1ec0019c7b251062248223083ad154,
0x2459c3b0001ec976f6a11ceb035e9e5ac7b001061ec5917152020d75c0922450c1ec00260956f8d7,
0xa7d973dc00a8478ac152a78083b0270ac2a66994a5838a553e538321a5863b00022698a5e955a892,
0x45cdb340fa3b000ad2626e8cbadac33e1ed7b8bc309f61ec00094671ecf71ccec19c00901bda7890,
0x5093e0c8f732dba6c48c1ec00adac33b14e02c0d03294530833428f70cf87b8f7002981a697a553c,
0x1ec00a608ca5e61a54295a94824891056b6a48f809ded7b93e2f1037d8f70008f240a01ec270ac2a,
0x6eac332c7b0014e6c40b0340c32d4ca3ec336cd020dd95a0e03dc001ee44ab0f75388902c0d0a949,
0x6129ea7c8c002a11e4731e2b061e4354a9e08c220207b0b4280b03550d3e1983e23ca0520f7230ec,
0xa84731e2b061e4354a9e0889d021701dde65a93e02c28514770008ca84731eeb035e9e5ac7b00240,
0x1b00f034ec980902617f1b0000b0408a8ec0008c2752b4a5b11a8cb002435a45ca55b1a5e9823000,
0x10dae1b00019c201ec776129fa7950544cb250931b18735e4108c225bc088f09d19c001647c1ead6,
0x7309123c7b0ac3c6207b001b01983d0a5861ec00a540da5a8c6082a1dc0090d4e27695a59820ac2a,
0x20cd732ccf349d79aa732b8cb0007e1fd4e60a95a58d700268b626632c00a7e9e540811bc6c2087e,
0x20263998ae3d8af7d5986189123c236c080000cf349d79a8ae2be737648220154200000ac2c61471,
0x20ea81ec006c89424e410207b32c801b47e35e4309c2a4189d5c1ae2602619a280b46561465001b7,
0x20c932556b1940098c801eca03e0661ec0033cd29a9d93e483002631ecae291f3a6e6b200009a1f4,
0xb3880002431b09d615700b6ce2607b00065a84791e2b05524354a9e1bd4ea5696a5d82a642ba687b,
0x9087d2602db386500080552431bc7a2746c1edb76140835c2c096c60a9ae1b00020ad66e8c823c2d,
0x3542194004198c1c6d035c7b00079b2c811fdb2415541f4821c61b1b000194731f1b2250931b081,
0xb347826c7d6e02d0b0901982400065080251b07b250976cacdae0735529e5486f5b089aa94e09c4b,
0x3c670006218db9194007782d0b06623c906e9bb18c640002421e871906751865231b11bc711b554,
0x74ddd2e071000431313e8a83803d3d1b000419a521c9123dae19843b18266140850c765c4388a93d
]

private def ch_0_1 : List Nat := [
0xe1b0a2491255758c87133cd31e0f93e1d9806042f87b001f77e1032d9d31e0009a0f8345ee40dd9,
0x5b06c1ee950340fa5a9750a94a644b6c09127d758c9a01c69a33cd3a6c7874cf91900057c155084b,
0xb58a1c40009c2b0a99119c001918c09c2b0a98a17db96e8672389c285b522eb219aa11cab0a796b,
0xaf1021f000a56971c298a65b32529a4856c33cd30369b575d420504af07b000a125ca06a07800029,
0x251731f400a5c70a60796ce472507c0007c1ec82a422a26c0f5b07b00105511215b0d30555d20677,
0x1ec8723a8866c211f2951f6475d47960c6e5747f234d1ac4dd1ec0033cf19b9027eab13747f0009b,
0x251b3a6297a55735a48719000659a90807f00097281b3a6297a55735a4871f000a7c3e0ce9e1e066,
0x21c80001b917db726c946ce98a5e955cd6921c7b0006417460185b96dc671c47c1982c6287b1fc9b,
0xb3e054388c002a11a2b06229eb68890018c62ad2ad6a119ab0b6a9e20c0026c94b5298a5e955cd69,
0x10c3f6e9ae278cb0009023dbb3200020c3a0d43b199382248cb0e66aa10e7b5e02dcb6000cf350d3,
0x295a5a97a6182b68098b49395420b199f3d8001984d6b99fad6aaa5698a5cd70018cb498517c41,
0x99a64438b7780b6001ba278d7114f63dc4d96420b1ace020935a8f80019f0803b6493424c088b4f7,
0xd7116da620d7000cb3e05f6e09235c453d8f7134b6932a70ed332d8008ad6a0ec082da30232c3,
0x2daa11d872ac29e35c91249bb2d80035d8cb68663dab511c498aa3003cd7001986b8200c06c8c0f6,
0x6e80817cf632cf7a9c2f8e0ca002ce9b44d4d295b540b1c1602087a734f7000761c9cd3d80021cc8,
0xbcf724e3195695a62973e0003dd3312198688453dc00a56d5a5e98aa982662da3dc002749e268ca,
0xa5696a5e9860a55b1eda128411169e0240aa82c64e17aa853a03c1277d681f88cb0eae3e4000803b,
0xb0ceb33d00b3d0f0010e342cf41c008c533a24316c23a1144002089b71381b48cb0d0e342cf40400,
0x43c5f9846d1f95f04ada6207a598144e117438d0381dd45c00b0ceb33cd3401d6815dd30d1700107,
0xa5d60a54144d17705917002a11cab06229eb6901000f95c9010e83519917a8472ac188a7ada3e400,
0xadc8c20aa92300045e9eb5410a7d344e1765de8b610161e9661fab723082aa51a002da60988a607a,
0x1243f8a93603c8c000f83e493b3a6d135b0115014697c5e80cad5334d1a21000805adc4e0155a07e,
0x340e07751a00295a5e98b317b5e49d034da1243f4d8ca000ca2318c32ea11dab0a7ada198daad447,
0x6e06d48400599681bc15b317949000a2d6224c155c979b306d1bd6446ac33c4eb7fdfe2e521000e1,
0x3280028acc6e86e490002749e268f63d80036ab51243f669a64d53608987485240517a5c8152655f,
0xa61b8a5c6da55844cc3e48400a84761cab0a78f63298c620460d44569d82264696e0f6002da32921,
0x6e295266b55c99a69927342cf311d975d084ac00b0cf13adff7f8b949c00620460d4456b9a760899,
0x24c996e07e32ad50455f32800b1e960ea95669a65c927341c3758c43f5d9420c77f52c002981b697,
0x43d078c6c33accfb3cfd2f1ff368002609326579a36d56e0111bc7e57c6f000da0fd844aecc5e52c,
0x296a5e98b3182a36c7128ca0012132845b684a61c6f36a9502a975e698b306f00172040125887e,
0x6e8a25e4eb6106d1f95f048154d8da0029f1029e4dd60050eb0010f41e31b0ceb33ecf3f4bc7fcda,
0x799371083e6b92c002cca25790e835669a64dd38b1927055ae340e157c3eb3c7e6110f000453685f,
0x84d1d48e7c4b00039ce83a60a43c000510f4b1841b546ad59a69927340e1b3c6d001986bac651800,
0x829224b000a991553800999f04214c000d335213769234227c8451545400929ce20a8faa4d343ea6,
0x4b2cc919d3991ce31cd33d082a3d0fa9a134b91d9f21c3307e0012c289baa4882a4d4c538e73a207,
0xa55723686d59960a781004a9fa8146612a2ad47ea8d9a69964b192769cd036435b3ea54dd38400fd,
0x3c5fd375ff7f0be311d61bc009a66838d460004d1183168d2e00008059774b0000341557c82000ca,
0x262cc5ce98a56971bc001bc7a1f89824c995e68d6e25217d2c4b93b035340e835965a3a3d4633cf3,
0x2e080000c0380c6805f92e47e001b8a309f5d8d29c9d94207b0007b184802d88c3d8cb3e06f2757b,
0x759db1d08b57cb6002950300ea5a971c17aa62cdb31b3955665a0f11e8803807e7f88c001d3775d9,
0x3f5fb7f8c42d8006e5b51c8cb000b67f8fb3f58876c3522e892d800381c32d8e13116875eb22d800,
0xa4ace2892c000fb3c5880d445650f8000cb17db71c87ab3cfd7e8e3375643d8002d8cb17db876c9f,
0x7edfc374e3590b6000c42e1f92e0002d8c03d8f87e8dd2e5f93812c22eb257cb6001b8a307b27eb5,
0x492b059a9e05136588151ec0032c5f6ded21c8f80002f0c48c5c8b6774fd2e1d932c5f6e1b727c7a,
0x6c012b687e000b6630300b88c5c8f81ec8bacacc2015f3ece01f9fe1ec006ded2628831eea11d83f,
0x166588142d800630300b88c5c87e6ded2628831dab50fd246596649c14469621f80022eb2b315f,
0x4921598164693a4d1270e25a66ada2d800b347662d894852b36921002922dacd1d98b6252b368b6,
0xb3cda3f46d59960592cdb00ddac46d0007e0bc31231722d85f22db9b30f91f8006dcf928acc490b6,
0x4e29334c7b39ce881e0a48812001153b60c48d208547b0007b1f8cb3e05f0bc316dc8c3e4721e972,
0x5dea1082c63c5b56d985612c017c9f6decf49cf92e1112f10e384d928acc4923e6b9a75992b0d6cd,
0xad4098c87b0006d0803b959a0798eb1b4003e4caa54da8c5a60e86d0006d5d57ca781004a9fa82b8,
0x2d8001e92462204105116847b0007b1b49f1b400225016cc8c001a6681a50d87e0004568e33688eb,
0x632da1069e616a0a846d00045231b56d85f6dd071b6c32cc7a33d88b3c4a1ee351b4005f17a5c80c,
0x2e0001ec45231b517d07b0ccfb3c123f574b01f92f0b30018cb6841a7985a82a11ec00a207e1746d,
0x368006d5b617c96265b79b6ce45c10b568b5deb74d07ab3416598ca000b61b4b32cc0017460185c5,
0x6d5b617c962652e3a26db38ca5f17a032b5add3461acd0587a598b3000200ec2f3dce8001b96dc5f,
0xc4ca17c8bac9ba57c820463d5d0a2328006e096264669b63dadd34056cd05968328001ecb311501,
0x217641cd03808041c003e4d1374807f8fb41c00811ff7d0a83e4003f5117fced0017c5ea360302f,
0x4ed153e4d1200e43b8fb696320fd07001fe3020d499253ba7f474ee000d0380804540057eb54d1a5,
0xa561fa5e9845c0017c8bac9b532eb3a86b0a79755d098254664b8e87121f0e98341c0c039765a008,
0x7e9f1804a8484004451745c0033cd0345f4480005d5770411a001ddb3ddba86b0a79753768cad508,
0x484d070cc23647a1c9dd580e13a000329076e096264e81991a481173e5212f8c27f202774b432800,
0xac5b59946e04964581ce3741027d7748c00b0cf17f9f92e517000e0309d61c8765a16205107000f9,
0x765d31e87222d66581b6b3410366b1994f6049777389f3d800380c241ce1324bc5a2b2b34766e1d4,
0xa7ab845cf17fc6d000d03d8c4309077e8fd31000774fd310e1b01d91e872580c400123774c4384bc,
0x3e5ff7d0cf3107e699a5262b55d1790287e000f1ae25ba78995d01231000328b61b4c4b0ccf04974,
0x60cee001dd200e322e2a6284749c006d6d217d170029fa8185a84f6001a50fe326169ea86a032800,
0x2d81248ec4048001f8eeb0c121f80026095199273edfe375083197a5d98a0205f22d3aacdc40e0ee,
0x3083048001f9c3049217e9f131012000122606649cb65ea3d0308220c8b04800381075a0e32d800,
0x630f662a9e0fe2c1b4002e0da2cc6d630f8328300b8f6a79755d1171d81233cd148268ad97a17ca2,
0x784bc1f8007c5f49a2b62f8c1308d017c8e285e21b50e8da8e0bc313f59f7f09f6d8721d9eb1f800,
0x1b9882587a6ccb60002f3f5f925c96b38b3000cf1f8d15d57c46a9e3429fa82a16d5b617c96abdef,
0x45b69a32243a608ca001b3a6297a56310e8356988c310006d5b6b3cbc444b3699a1114eb105a3,
0x1b91f0c42552e32866961110e82076cdd36a981ba9759295059343100087d830fc7350986088da,
0xa127a3a8f80020d496849fd1d3b8004cd3438a18848cd332148751838c00a606ea5d64a54164d0da,
0x239ba3698260c3f4b54212d0a38e95a5e99a6a9ca7612388b54ecee760ab3e12547213864ea2d400,
0xa2232310722d495329a66803a2d40011501328004b8ca699110e9dd76da0300af2e4c5374c625df7,
0x82e9c8769a466994ce97a54ab000f84951c84e193a8f800124b0566038e3002960ea9519ac131000,
0x76cc02bcb9314dd319f7239ba369826d1833ede84b4eea45d83e0abab0aa86212588ea3c29d334cc,
0x374c6834da60983420734b5863c8224e5354e91838a184767f868ce338001c876328c438c66445dd,
0xac29e5d57443cb50bc312adb999c7c33845b688c2261f254ab000c496260198f14466e775db300c5,
0xa74cd3320ba7214a6925a667fa5d1da55d84ccaa4661d2a800116da230892558287c3b230002daa1,
0x2e4c5374c67dc8e6e8da609b460d083ed4a7a0083892d588aa39ce982a08494aa000f8862123a8f0,
0xb3cc92f111198b3115a327c96800aa002a1ac29e5d08c310668da8e4444d0bc721d9dd76e3d300af,
0x9f4b3000e73a60a821252bc00a25a0358fb7e4ab000ab5f0aa280975ed734900c039642a8002a9b6,
0x60983209030fcab256b3710af2d4e47dcae2b4b33b94a38a18859282ac005a16257c0b2d4004991e,
0x8760ba6919a6533a5e952d8002a85f22eb26e5ba6d4cb238a1a84ca202b019a9e0e84d5d5745b22c,
0x31cb538236a382f3ecaf8f482391f7239ba6d05f76cb9315087a14a2cce284a18a74cc3a8f03369c,
0x70e95b048c198c44444d775db2c0dd318da7ddba238b6002cc23066311111358260dddb3473308b0,
0x2a8f92a800438e119966adecd31000280a125db45ce98a56972e400a86b0a79755d0b6a608b1a297,
0x29822e97a54832a86a2dacf439111986a0012170cbe308681a9dd6d8c443a365c8fd259fc1a800,
0x2d8aa6d45f1cc00485c32f8c2775d3439002f4668084d60c736d89f259a71cc002dacf43911198aa,
0x485c31cc00628830fc470d80e8ca2a0c2cd60c830005fac9ba32d27239c32d4b05b1f7390aa00073,
0x2953580e1c1f9a516652496acd0a710ee4a8b352a183880e000736307b3d866a797520c5f2a8cb,
0x7dcae2b40e560b6accee2a94a2cc1660d490e00e002897e4fe2d8003b94a058e2599498610a4a8aa,
0x1a8001f8b91a8733e4ab6307b3d91719a9e5d48317eb26e5ba32d272bc8e2d56c8b0e4209030fc43,
0x1f8003d98aa7ab55d647a5479a5c70a608a1cc003e66e99ca833cf19deb82069e5795d5d6cd376b1,
0x5d57491c79ac4ae3755d1b9c0255ab2396c7b9f734c7e00073135111f879adc70a547e00247758d9,
0x1e4831987f4080e002b7a540ca5c705769813421205c02e9477f0fc20c001f8661fe9f4083c1069e,
0x320661fe9fa796b5b08cb3d0e811f434c12000120385d18061a21b91f24b1a8d01f9212f8d95d647,
0x980815795db340dadc6a001022360134c6a00012185b71f0661fe9f2369e5b0d380604408120006d,
0x4488c002047d0d322800174616dc7c1fa9e5b06a811f434c6a0029fae19d0807e0016c8b06a96020,
0x486a1b4c80e84d1fa9e5ad6c8b08a232012f9028089569c91249bb0480034df1ad8c240891775b0,
0x70e0104800048cf7d1f1ad8a32f8c223c911fa9e5ae2c408661a86d7883a135a76c095449f804800,
0x17c8bac8cb1a8cf29ca37b8be309eb1a800201c32c1f71a8000485f180cb9a0c833c7ea796c228d3,
0xac8cb7ac6a0006a1b48c235f72c0b27746a000c2409dd199112340033ca37b8c2409e21991123000,
0xab5ee1e4aeac48d0006696020980815795db340dadc8c0006a34ea87b8be304c2409e2199111b45f,
0x601866733cd37dcae2c9db234001a85d180612310228c8d34df72b8b276c6a000cf28dee28c00,
0x34ca7000ae2c9db759dd17c8bac9b96e8cb244b539205398a3199106c13a0e44b608a30003c404a3,
0xc3325dd2a800244926eca70005f22eb26e8cb244b5200e430e0528c00234a7290a3234007b9f7,
0x22c00788c030de18145f22eb2390cb2d4ad000a31b4aa814ab76ddd318a3000bc44512802ce254ab,
0x4ccae374337e23e618952446871c6a000a728ccf2b4c9814e52ad8c1ec6d0fc4322eb26c08212d49,
0x38001fa9e5ad6c8b06a2348b174601848c99eda0f04033cd34de77348815795d566cd03415ac6b7,
0x1929eb14f609592194002eeda098781900094d5c02c12000651906f038870486a32090180616e07c,
0x5795c204d27606a0005c16ddc760bf1a8009d4a025d69a5696a5e98972702f1db299ec1601217070,
0x1f8006599b668411f00075cbf349da5705c1e0007d2af19465000b82809770173a6295a5c6f0006a,
0x1a88c0006533c6a2a0ac1e0b79c298a5e955a4a01f95c7a4d222c001705baddd02747c0818b61cd5,
0x971d4190d4365671a8001fa95a5a971c298750f54319228c005a47e1f8007c1f57d8bc2340033ca8,
0xa5c70a625c190090295b1e00022cbe304c2234cf2306a1e1e934cb71705b28ca05a695a5a971c298,
0xcf22d5e57081349d82a0ac7a48b0005c16c781fa95a5a971c29851cf56490c22c0028169a5696,
0x13446435ab1a8005795c2040828c12230a0230005a56a274a30029504809a589d2edd0080794a48c,
0x170085707e000090295b1e0001a88b1948d2c1ee2305c1e1d01f89d26a955b696a5c7002e98a525c,
0xa7ea0612a122c0025c9873c810006a25c985bdcf2047e2756ba7a9fa82a161020431931a80074170,
0x1946500169adc9d1f0202c58b22e9e5646855c14a508c51ccf3406529c003d5131948d7c8c223000,
0x71ca0a6169a5e951a80029e950280da5a971c0bba6021098b163c0802eda59e946a09d2314733cd0,
0x55d8a481473d513411f229c00a540a036962ee910808c0006f21c9023c6a164585795d16c81195d0,
0xf18b614792ac00164585795d16dd223169adc9d1f0661fc20a7c411029162e9e055595123e1a033,
0x2acad171d22b969adc9d1f0af002951e2962ecae0015e5706e56295026962ecad000209818711423,
0x274a3740081715c16c000c83361833001d118cad2bc5c21eb72e1731f09b16c0016c5a5785a001d1,
0x5655c0c83c022609713a1be981b887a5e5fa54295a65e28029000ae16c6f21c905a4a04322b0cd93,
0x104402386ea7c335115da78155b0ae0015e5606e2b4001bc8f26c000808b61e9e08c2262c7917184,
0x744632ba95a5a97652987008724592748251e45c6155c3b00b0a4002b45c74ab72449e198b870196,
0x971c7b6891248bb230b10986a1900802c6359e8f1354d16c8db0ce01900033cf551c5b0002916c9b,
0xa206821dc716d6928c912488d232c3281d129c6326c00308b07b88c002950280d03296a5c70a61c0,
0x565d2a789da7c7f29c007028971c912489d1f038ad43a89d896703029c00080b122d8b0229e08559,
0xa78a7002b76699bb684aa7a273d88b0bc6400029164585746426ca75a57321c29000a71ac681aab7,
0x6aa9e0bc885b0140554d1040021ca729c00749d025cae000912486418dd125c984316f275935ae9f,
0x5d56c2e92092147ab0fc3fe6e22000574a72e28892dc61be4a1f463256b71919a6588e0f0411029f,
0x6687c66c9d26ada5b4102bc002e28892dc61bc7d18c6eadd9a1f1960f04023a9f0cd87a793360c2f,
0x3d5ba52ac24ab61cc88000411608821c91248af744972610c5bc9d64d6ba7e9e1040018c6eadd57,
0x2555b51cfc9ba6c36c4a000882509d2e0924322f1084c4d59a66c4a128001f16b134987456c18c0d,
0x1e04a21cb8a224b7186f2508e0c4635d47c2e9201ce483e48336c4a0004a2449ea224b5d56b03120,
0x280d0307321c91248835f96b26041000942750c5be2f26042132914fd9b0b883000b85d4941cc00,
0x5b0632b40d03c73981870f0730004a0fa266282f1cc008aa280bc4a000ae10695a5c70a604a1615d,
0xa540ba583eb71846158f8a045121860f80020c4a0f8409783e0026061c3c20c0091e8a21d6b261d1,
0x1ce9e1e010a7cad92dd121c8f2409764d0c0f800250b821c3e18dd12616f5c09d0f8001a9d11b8ad,
0x3468a22b755c926a814948950a4001bc97260875bd6b274ae1f85910400104791645c5795c0203e,
0xa359312c9da497004c130005d18061168290f82022e9e105d1a44632ac59160ae62cb15755908423,
0x10400578745669ea7c8b080130f8a05a695a5992655940ac130010c6483b0dd990f80025c984316f,
0x3d1d87a4a817400236c32304a00296a5e9860a5c0ac2b00169a5696a5e98721829705c0aeda64ac5,
0xd0324d45d0002022d87a78230898b1715c0213a0ae9528d581a5845683ca3a5f051200b54b128d2,
0x5f745c623c9021c13161cc17497260935ae9ea7c8b0810c64c13000412805d0f90c22d8764a9e,
0x1715c18000a7a9fa808b64ea124c5d164582b95d29c0a174007307818cadb4adc1703b890641b85d,
0x1900020c985bc7e5ac9d18400181394d4481025e1800012c396719b6084da6297a56b54d18902059,
0x4d5361a987112602616f1f89d18000164582b95d29c0d1a80018459160ae62d5929c431a29560a96,
0x1645c35c260002022e9e190592b98b098238bc9d5ac982559e0980061c610893519000174601922c,
0x62d3e1702857145ad00b74662ad490261ad18000430252418c74463174000985d18090249d12b863,
0x9867a485d0808ba7860164582b98b5655d248211a01589d82a44382066218c26001871842308984,
0x1b84063c60000671c58c1982c174007142623c91744ae18c591715e570ad1b8080257135c7709800,
0x36b719aceb683b608260019d64c20180000cc830802fa2060170ae2447c136b71c2950cc0057a28,
0x5d247114952261f098000bc2e6302e0002625c94744631746d1829f0ce9e164585ad6c5655d25468,
0x1ec4561c59161d262d59574312241503688938910bc00098877168871897250630b88b9829eb687b,
0x970600028821c8f240412803361c460d44562d8f1706e5786000059161d0574650cc007469198063,
0x18000181c621c8f240412803361c35114bb97e5e0887111d390cc001803162c5917187578351146e,
0xa565ca5e98184000cd8c1eed26282a0fd354d86061c5916068575c7700150349193833000220d194,
0x4d4230ad8ba545c5700828c4a33cd2760fa0ac00164581ad8b6084da599ca549b1640097a5fad436,
0xcc00745c621c8f240410f8a00bc0022e9e0bc3318dc621c8f2404128061b6a62165871143c1119c,
0xec256482b0018c628490980004c260ac200bc630ba8821c33175920ec37628130008f240410f8a0,
0x200ba8821c2b630f61ec261244ba799417d9850a27a587aa5569414a05b1ca054691d0b50bc00,
0x4ea9409c92a203e000338e5596107a10d8747d291805c570080513aa502724a880dc001a47456033,
0x5206621c912480c7228f2809d17c4a33cd2760fa03000160725644400187180231c1a71715c0200b,
0xa3c87244924816928ca0128d2760fa0f800a5697a6182b6860650230f87069c5c570084e82a0b5de,
0x28e4f03000630370dc000f98c1ed8a1802a0fd350f800114461823962da71715c2b4084e82d77866,
0xa784461c0c0d4320d18c4d53e09c0c0000c0f8336111f4a43d0f05c18239570080513a0ddde21c92,
0x9c004f9420f58b1715c0c81402d3c0c8005a29405499a4432000350c834631354f8270bc000bc8b,
0x2642a0005c1d91f0c8005722802c4ca5092265b00a80009c2aa218a21c5f0c82266097251cb5ac95,
0x1ec270a8304d13a02c22a522a668992584772d8a17c27002888a02a4d04c08d9a0a8000a80b19a94,
0x5d175255cb17e490a94a0fd9d23ab6444d176ddd4202a001153a1203b4d6201db3ecc57a02a0018c,
0x36ac08a975a19aa61820a89925c985fc28001b00a887248910489d8b2b6445f27d9030a8001d49d,
0xa866264980496b5c09d048000b4474ed3a034228999817c97251cb5ac950a8000a1344ed3aa540b,
0x22e9e111870bc325700809c451198b0a2888a0870493c4d0140b42519822264988f2535ac9d04800,
0x88000ec254f4480884c4d0085722517076115896605f25c94728220019a114ca101866405f08800,
0x7a8d809c00a5696a5e9860aaa12d420340ab699825c945b00d000226307b098496605f0cc97251ca,
0x1162d020104d04d6419b17c8f246266042822909439ec7a8d80300009cc94391281428002cf299ec,
0x7b1ea3600d0005a04c62030120802ea2087034221607211227a784b0e69f3d93d0944864c9424d98,
0x9424cf7a30870462d0341244d12815dc81092244a4951f83700d002cf09ccf7d0120010eb3ca5,
0x501420201012d341359b2709e6000a000090293750048024004ceb712196619891600d0ae3121c0d,
0x7a8d82f81346e82a0cef028009ee793bc13002a4758120010e44d1277204344110002b8c48704000,
0x29ea7ea0a86a2025330344817dcaa8c0a0409424dcb3dc5821e2d021341368f0441233cd17d0a5,
0x1359b4fc9e045716000d344dd759dd2a8c280c0a0008a425ea308be7760233cde04d1ba0a833bc0d,
0x2a1226b060a9eb680d0000ab69826229822458a5d60a5533040404fa8a250933dc878b40805134,
0xa5e954cc1026498205c917c933dc8723d6f8b6622740813293044001244bb6809040988b9a421c11,
0x1725f49103400035845804203d3d028000802e0ec0a0341125ca1040bb024090001160988a6058,
0x216305692246375d0955c92051d0444d2176cdd02800610423ad4102163056920349624c957240d,
0x54df59eb1380a69c1ec2f011000a22449e5d01000291b3a6117c0aa5a95034ca225d226abe1fd41,
0x45a06054004bd304c61e04c00a16864c812000ca225c7041ab9899ba489a27c5f2c45b0208dad963,
0x2805f1280d33c5b348f53cd67b3ddc2d0ac04c1539d1b45012034000552281e06470150020a8211c,
0x99260819485f98a8f040169441600011610eb109724f5435048723c900222f28d6a6ae6266dc9,
0x770b439d1b450ac04c12028001ec2c1140922d8762e9e1604d0c6da028160440d6116002c424dc09,
0x6ae6217c0a1a07271c5b1049a128a0028005800b0517d4f56928e8e2816b128cf16cd23d4f3b3c15,
0x71e5f105ab2685f2805b1280a0004d0e98b6502003400668202c58b020460c442621a650c8723c90,
0xa559a69a5f2c4872405f0204128c5b2804a040006300d6680a0818462c460c588698681c88723c90,
0x4400028101c18ba54201244b6628d282c15a4870280010c304f84b1818461c681c9c797010a5838,
0x488ba780a04058631881180a000200b99a6504c0e143048001c18ba5420669940d998281695cc87,
0x48001d06957d0b2096c5f8878d8e8455203f8b67bdd42a4110001210c30a46606146c1d81000011,
0x21c0d0000a1980d630f6a78101c18ba54200b8261244b6505f6614274412728720440a001051f487,
0xa793e6144ba46601b076034001c18ba5420adeb517d987441272aa11a472ac18372e9e0ec952e96b,
0x6985821e515ad6f274080004d1318ca50430c13e0e13d02c0f2c5364180b000660344d630f610c30,
0x3497264980207062e950819a662b502000020206699813449630080008ba780b668b108c2102187,
0x214860240a668170601950c090001e0681c4e40a0001f06c1d4e40900024038290305615c5e0240a,
0xc040140601c8421486024080280b579541400a0004f151b902c00154515500a0000200c0401484,
0x100803010050180721085218090200a14853139b90040000402
]

private def chunks_0 : List Nat := List.flatten [ch_0_0, ch_0_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_0_ok :
    checkRef 4 10 1023 31 1064 55 0x1aad40000000000001aad400000000000000000000000007ffe00000000000002200800c21ac01d0000c12c85b425f8006c108040007f0050320213fff800004900227fdf80001800000274f800000000000000000000080000000000800b0000009d7a00302400d540034336e451dfc0002881092f28fffb7ff4f655ffc000000000000000036f76e651ffc0000004240000fffa613ffffe000006fccb7ffe000006fccb7ffe0000000000200000002600000000000000002b2b049db440c000400010448080051fde36bc3debc00000000000000000800090c0000c18b9b06d4cd000c9880000000000000000034800004006d577ddbfd5ef81699d57f8801fffffffffffffff77ffffffffffffbc45539d80010007f
      ((Nat.shiftLeft 1 48, 0) :: F_0) chunks_0 = true := by
  decide +kernel

private def ch_1_0 : List Nat := [
0x131c6a0e8b2588f7908c001a60c84568b0dc33095444c6bda90e88c0000101005018882308d64488,
0x83715002c642d0781314001c662f0ac2713001f85d4960458b23400230331204f725b06bc8a1142d,
0x23477c4c966481504715549490597f20ab9c5ac6b250823400358d736210c5800c50d635e0a42d07,
0x23ebbc5c00c55e7c4c90c540027096786f825411c5552c5ac6b350bc54001302eaeda423c9224d90,
0x259f87919223c9204590236bd69895131e1230002371575c771f035691760b0165248d001c6c4c45,
0x2189e58c63ae48d358d782a0e42315002c6b250823400230230942872550561552283a02587c5c9c,
0x7e09e219ec58c63c5400af5a60c845719a2c370cc255113315724240d9a9c600028898be1f8792b6,
0x23f1b82a0b2c4ef3b640230004210b83f1b0001204c1466f1a001c6c5f0a60b09c6400c549c259ee,
0x795eb25f150008cc60487248ac649c25b157e1e4ad82e2189e5d96318eb90d48d35b1a5241666590,
0xbfc8c1a56cc7082c700071b190fc8a72719003152187cc62b90e0356d1ab08f1c0009e25de4c6000,
0x5b31d000321144dc3151c271c0030dc3f0f001cdaeb19c71a0ad832c1b05c0aff2326f1a48c00300,
0xf700ae5a6732ffc75ed200871ade9692015b08a0943f254786c30c61c4ec25605b817c780020869,
0x72f1ec7800680301355809da90b44352309c330dc3eb7c43200004b0e5a0c7c00c72bb680a00e43b,
0x80f230030dc3eb779b11c2869c77095aeb924a9c19d6ec5ac7c4b220031c1170dadf2100310c630f,
0x43cef8c20342b23000d635e0a83907428bb93324001b0c8cd635e0a84109c8c00b311c43e4c3b50a,
0x2e8b8ae533ccf0003f1130a691585830920023795ed1a71d5aeb9054922655c60f2319d64c92cc,
0x1f16cc94007b6cc1a71d85e1eae5ad3a8e94009260cda820676c04e4715c44a1b33d364cd3999665,
0xc756b05665358d782a0e428bb94e65002cc41a65304c48ce0342a650023042a03328cc996650006b,
0x6bc956c5aeb779882c932200321aeda6c8b2371eb7c3309a49485455b228a408f25795ed26c69,
0x5d9630481618d5160d9510c9025316a3322001a279b0a10c82c257658c1618d836549025316a3323,
0x41e03c98001dc7c5d8120595160c34242b8a2c8ac98002449928d80c9000c89a6696bd0c156c8c7c,
0x8cc7f200ec3dc02ffc7a65af1cbc9322c9880c96b779834c75a32300069abd0c156c99a2b1d0e,
0xc9c00725cac78925698305b1e0003b0f6f75808a055ca5709205983c7800adde6c2868217095b665,
0xca80062d82243290008a262f771c3b0ce6fca000c283f11045c271e2289862d826508f055ce55433,
0x3e6604a000240922518c729f71195b05d6419da51295aca8d835e5392104ca800b310644ad18d0e9,
0x5d6419f16b310644a33b20da39cee87e1e400cb8d0a44a2e2b94f14c53098a5e001294e528978f4,
0x3e4003e0f9970f8000e639e4d930c0cb40085e1f2e4bc8c32c00116878e639e4d930c0cac001195b,
0x2cc41b2c4032b56c173a964cb61e32cc58ccda3e6e2b94f14c53098930001334e4f8980f13d256,
0xb20924c1300026f0c42371da9ca72a60e810595a1284e6969397ab8728a44c0d6360d794e0e39d31,
0x25e87e2941a1f000d7400ea446cc8cec8470da33d289780005d6419f16b3106cb32d878cb31634,
0x4c18365490250177dd6419d30000164c18ea4d972404e2931e87ce7978d7446334c000952534725e,
0x994791f70d795edaf1eb264682156b5cb27c31c6c2721ca1310e43b0f5a5bde735215b71c23055ad,
0xca8009bc390ed0a562c61109772f28000310f66fa4c0068a700c61f0030ac318e001edc54834c400,
0xb2a93cb8967a48087f280c022caf2a4c000adac642b2e000967a5ca200a0af60126f2b000340f9a9,
0xfb2a6cc224c00023130bff00adb02c1b05230004c310c3d311a87d5b16b2198ec256d5b885c5aba,
0x1cb7203fcac001284b6a82209958ca00087c791f60087c005b457216015b89b2680f0359a87c00,
0x10d4a555ce0ab3100044115ce72831229556500ccc00072efd1284b025ce55431cbc000fc3e6e32e,
0x3b3380a011f4575b7340008321572ccc00739ca26332000531a06a809f124c94cbb30bf5b802442,
0x651ca22b3700332cd33587c92265830400ebfb3380a0121f360009329182cd40026f292921f24983,
0x3733cc334cd5948049a4c00072b30263300003010db3ce000cd831bc9b31082e55409032862408f,
0xcd6f41e47d8020224868ccd8303826000220982756022003314c338cdb370c44413d559d80c16675,
0x4027cce02cc20126c9a66b300005921c575f730000681aa0209c00098972821f1a06a8082600130,
0xcd800c4a3041117cb23b4032c0006a1f7336b1fb21f340003111d5554c4acc40025c962818d23d85,
0x1a3330980080893291857c5870406119055051737ed62c384ac467257846a0b2c358d783a10828bb,
0xc44754b2f13f2f000832173302c0d039952649a7fdff00026c240b02b0ac3330cc5c726c98cd336,
0x5784ace00011f317280a0308a26194cdc002649b2699973809cc7300000b0340e60d3065494265c7,
0x6580ccbc00cc00b0340e4c2f4654791f499cbe004c000cc337cc9ce11898ce00c03c1065b3000160,
0x4c03012c4d10d515580b4c0006a8264c0967283e118477389bcbf380300f041964c00002c0d0395b,
0xcc89660f1323e1f001c6524960b1c973825281aa09e1f87c00a619513c967243e11b2fcc000089a9,
0x6a4230a025555c90308a258986514b003302649b26a1f11c2e7254b2580c6514b001cc87c3e10dc9,
0x1195156c32041aabec68cce1f001c61103f115c922898c4d826508f031ce5543387c0002c0d0394b,
0x5801015c001645515d6815400bed851a49023dcc7383256273124576af300021f259c90943f121a9,
0x13869563330c9aa52c000400e56d6057b091270c6af0e1640025d4b87f0902b0c6370e6adac13b30,
0x24c947394b002ffc01a911857166fb52d5156c32031aa711851a08f24df215c00c240bc330e6adac,
0x731f60ac786af39002fb87d6c5ac820558552f307389223df6cdc00254907df30000681a5b187c00,
0x5f160ad8161c9a804826b6f6979118ce3239f3b002d8978e7978001e07c8033a0014bcc1ce2488f,
0x5454856c32cdf3b14e1fcf14b7c46a1adb1cf40009e026c46bcf0005b16b057396109f2773a5b9ab,
0x979118ce3239c570020080882d040014e1fcf06b52df1d000004c145d56b1af3f000460d9a9cf800,
0xc270cc39ab6b04e56160530320af37d016c5af390558427c9d733412017005f166049b804826b6f6,
0x37ece001f2c4c96ce4006a9b00e84e5833700309c6b0a589ab13a5e001c90943f121c6c4057cfb3d,
0x4363f830ebd08009e5ab56c800e84ecfaf37100d23d990254a5bc64b3901402108acdacf400b3acf,
0xfd605881666999cc00952b43d0af3a6c35192f6cf400b6d004590d8fe233af43000da37e0a40116,
0x13b42001f825dc67ff275adff0033d8020220f3d0007d9796d5b885beec2cf49626194cf400cf444,
0xc29c66b096201f8d1000cc08f73b4200337cf7428049128d86cf400217337fc7d5b70904b0a589ab,
0xd10001df0e1f18e9db09139516db3ed1000cf74261c0905d70d10777e09671982c2b09cf4005bb09,
0xcc0916640e5af16d14e739adb88d0dd18008d63648f4500032115c6c40967e3446ac4e5603a131a9,
0xcf400d133d0cc4813daf6c2756db461dc7980a00217337fdff001abc2844c25555b40921587bee01,
0x3a2e0b550bb5400806c521746002027e34121499b17440007ccea027e2af26497215c611742b144f,
0x9d5b76d9b41330ac256dd1080d18916640d5ae6f0571665345258e6b5485bece7b6e23436d5002fc,
0x7fc00139581303aaf9b4003397fc230a025562765540961f3023f3db57421144c6d1b30e9b30004f,
0x6d1ff0a0255615513009afaf8b09e161f0004491bfd631f0829aec00b1b4001af6ac4cc395163b09,
0x2559a652fe259f8af877c02ff58c82b003554b16d14e64222f3fe0c844c4b54000c84571b10259f8,
0xc019971092d1000719ba25869ce5529ac2e9e40f05592cf4000440a64b39002f8b09e1054111a491,
0x34835ed3950bcd28003fd2343e0dd24008de2f2f348000dd3a2d382cd73fe2fd1c0067992bfc0e,
0x3fd0f8360c824b3cf400d2f4ad2800258986534d0034b8d74b0009124ac5d3000c58d7be6522474b,
0xbc713001b008c28095556f00961ed5d3199cf59ed101625afcc4c8fb540005411d35f81ac77cf74a,
0x834b70009626313719cec2892c2582c4c007e06b6c4230955502587d133d0009626313739cc23c2b,
0x70c230947c561550e80905411bcdc4af98758afe9e48f2489564201d1c82b60d74590d8d6463fcb7,
0x34457002e3bad2d6d0004e136badb300345940d62a60e3fc006cc5309db4b544f13b137e33d1adb1,
0x540531a86b58efc6c34c6f07c66565d2416bec823fce8b80e542e0b358fe8dcc92d5b36d13e99a64,
0x12c4d9d694034b7001cd15c8a2dca2271c6c28440fc45c2582cd59452c3313d58554090540c5ad75,
0x7daa673083d2d14b6e3735cfe0003012c4d7328b240d1000310f5a90b9a714ef29bc8f4c1c57104f,
0x1a93e000b73454b3f826257308061f09800731ce0e44aca02b23da909d467c826098006c027d0b30,
0x45237900d62bca7842d500235942522a6640011439ef66d000642f239d04b41b30005387f407c5b1,
0x31335b488dcbc368ac85d8514c98bc5cc0f42e6a73d0020a840bbc4c008d650358a92aa10b6000,
0x9987026d8b573dd10a929e3f09800d22379a9cc26185720e7cfa94d10000f5a94c02ea4e6a14e6a,
0x4cd344d666b5400b86e44b2e10023fb6500215ad7c464d1000a0e82cfb3d000d6c4ca929e3fb6000,
0x328bc71c98614e736b1382f34cf74445cc5bdd56ce0850c104041fc7edf14fa185ac79389ad402e1,
0xa2ed8001ce71c301370a11556a5f09a58e705d95b600061987b549d28c0960b09c2ad8d22379a8c9,
0x4193d1c000480b64f490004510e96be00905c9c65b47003488de6a25d14b6090253308061f0c04d,
0x715ad05f00656aabfc161e4785db4a00097275912419cd1dc47383dd1c000c04b13556d2551d1c16,
0xc003dbfdce52d892434e0003012c4d55a8b2434b6534ad2800c240bc2af371c3dd2c005444510e96,
0x12c4da2c90a5dc7c284510f09a59ad6a67405f0014eaabfd631e2d5001ce52e01cc21fd3c00d29c4,
0xb6000a5dc7c284510f09a59ad6081724995aa8161e6b3a5c00b5492246d835b1335f47d3a6ad3c30,
0xac885209f9a5c00d1e979ab4ad2d82a5c0024329a0c0b0b5adb60535b078209fbd1c0058c78209ef,
0x275c46183dd3eb20003012c4d55a8bbde9725c9e27586d24905459c11443a59c56b417c02ff64c16,
0xbfef7a0dc74fa9b2156b5b064805fb2887c65edf8a744c58bd8bf4a00092d3c3d9a9c4d1c0025c9e,
0x2f33cd201cd8a2cd000c02ff5af4b35b1635ef982a104274b002378bd0ad2c00bf1c4c003b0f439,
0x1f229d11f135ce24011832cc5b85334d13599b360034acd03d6a6f3cc40bcd00071d3ed2da9bcdaa,
0x402378fd0a368cb82f44001a94c1aa5ad6c5684acd88520ef76bb3ebd480b662945b36001fb7f079,
0x8fe40d10bdcd0001e0827ef4e00100d123f82085316e17edfc4cee5b892cd1000358da8df4a000d7,
0xa5eb2d1d8760809c2414c2b0ccd26a71d3e26185cf736c003b0e6ffbdd6b5b34ad39ad8390035ce2,
0x5b2d51e33a2898572112cd0d7c4e0ecd8008c2326d334001ab8311cb540009ad5cd09128d8609800,
0xbced502c79ca1aaa504da5000d12102a8a88ef44000a929e3bd1000c003d0e6ff71dcb26e9b14d6b,
0x1f6f68011428a32a50008ecb24024ba0f3d26c4d289c56a9f8b547dd4000c4e0e828bd2fe5126dc5,
0x3af0a5bb09cd80060b0938f0acd9a9d1230a535045ccb314bda0e0b0b90071e0826c64716f3b540b,
0x6aed572dc51282b4c146d4000c2843c25aa5b827d4000c003d0e6ff72dcc26df8a6c535b07c832d5,
0xceb514c1c57e31c1f5aad4800cd9a9d430eceb514c1c57e31c1f5aacd80058d6c14f510020c3af50,
0x9a89b4c096731851284b5693e0596e66817d5000715f843dab4704f845ac09c809c21c41b530030e,
0x24dba531027f36304c438f54c003b0f439bfdcbd450fceb416adac5451c2006b41a1ca5000d4b53,
0x5f3600294244952dcd1731ce52c3912b2823c27641f67c86420c794c15a0481659a940018661ca3,
0x1a5f7cda97acb476c18261e8338cdb831014263b82a0b32f36001cb733412408061e830242d5c337,
0x27cdbb558238f3600297acb47609fb61e8338c8536e0c6c1014263b82a0b32f3700201214826b5ae,
0x998cd32c0072dccce8942898661dc827c0936d126098538f34d133400336cddcb730942898661f2b,
0x6b734a5eb2d1d8261e83c24e336f0ad123071d0a829008ee0832cc5b860b4d13521602289fc4cccf,
0x4d1354ce0a998c5cd800841008eee13153333ccf000eb472f9cd000c003b0f439bfef7d47361f078,
0x28b3dcb1f17f33633f51cd130714cf00085ccef702f2c9bf2c001f17f0cf3accdbe5018eee1330bd,
0x61c791f70938c0936f0ac33448c30ec47344f9c733e017e32c2633dcb0009ab31bcc0bcd0004f9c7,
0xc2b0cc3b10c47448c1c7cd82d6a8791f4cf800cf00283cf44d260a26a9f81f73600297acb476a982,
0xa4ef3ccb2c0032c33cb73474f52daa23c271e5f633c0061987024db33d82c409fd48cf0030938f34,
0xacb448c1174121934400347476a8b752e01cb0b7002972dcd13440009c85ccdf7bdd6d02c8fcf84d,
0xb683a5c006a93e3449f609fb38c85ccf448c2f702d179be19410d10020121733bdd6d02ce39bf50,
0x831be3ac805c0b700026a50cb6a4cf2dd8661c0936e973466acc4470b9c5bcd4a1380dbe4260004d,
0x2b6332dc002dccb388e1838b7002d5832fd72e86424802750182970bd63ccb5114121b32c0038ed5,
0x275fcbd74e444b786e0b2d0cf000d636cad8cd88368cb00085ccd6d9cf090470a615846acb7358da,
0x34400c270a6adac33cd13063e8ce4d2a0cf002d5831cba189d4063c34400428e7828e2b56fd72c80,
0xa5c00058cf5bb163450a39e0aa532a446f48c89da5000571c81089dbd2940023330630275c872d12,
0x842f9426b20010a3ba0aa5f2a10b2b43d5c2760d3b5fbd3a0b2de97001abb544e3894cbd33b275c8,
0x4b139001394da689a4d334c0033d5d33c00c2842caf095809d5b81705583a529757694000d7c5a0a,
0x82cce334b6328cc2c61e822e133ceb5c0d34b6575013d4ee6933c004b12d969404f6694b400b96e2,
0x456056c4233c003450a82a946b0cf2749f72e01b54822dcc482cb7002f47ef4e044e22dd85832d5,
0xbd09d721cbcee970030aca842caf095709d5b6687ec859a000d28cba50002de37428ed82e6800015,
0x95d404f53b9a4d30013986d3634a63b8d2c3480039ccacce0bcb4002749f8d6016d082cb00056d48,
0x864c58d21b290806f84e53160571003b928821392dc00330b42c61e822e1348c6446f55711e34d2d,
0x728150472a56d3d000cf61584a52b22de3742a0a9a1ab6b297cfce2cb1fbd3b2d34e0b217339cd04,
0x42a0a4463430cb1b85394ccd20023742a0a44634328cc2d0c32c627b84d234800d38828049f28184,
0x5013f988b2001394cd28b84ee3895bb8c002d0c32c61b82139b85339a000805fc7c49f291ca348d1,
0x3b8b2000b14020ba0885ccf2a446736fa34410a486cb24a000bc608400f1002e32c928b88f14b25a,
0x9a4d10027387904388008ca688d13982ca4217337e2736f816c9d0486cb24cd5cb844e38af956cf9,
0x89c8582ced34cd1000d142a0acb4f14a0b2318c1444c5b86f54d1333888582ced5711e4b6575013b,
0xe6ff4fb515ad3d6b5ae33cb7615841f294ac8d23449d27f3a2dc003463742a0acb4f14a0b2314c0,
0x86c857ec7d7c539b85332c4005ad734c00e035c4674a434c00c4e0e34800711f8290d1003000ec3d,
0x3c63286d8525c165684a109ae201be139ab2c9282c800729c4445308ce328d26f41097330c32c61e,
0x4c00d02cd15b87c2c400a4ef39bcb28de33304c6444e48c20fbd497203412c8004121e458bd314cf,
0x24c5001cacf8cf61694348b135d118ce34328bd000531a8687c4b2000d335cb129201217335d0b2,
0x2907d34d84cc56f28c806d25e9e633434c6834d300011392336d0c9328a3d4e3d830af34c0061588,
0x34f000e6ff6b56bc90d7721b44463334c006a5c5bcc0e0417335f4834c3012c4d558d3001aa710d1,
0x328bc450e7cb60b9ca010c430290bd2f4008ccc6444c0392f58c184c409f27600d4880834e20009a,
0xbd831410a36b984200e486d280003012e729bc0e3e4006a8b12c40034cbd2f4005ad73038f1000e2,
0xbcdc43440e37c7d8bd281292c8c8a327984a1011402f48f50d3360c2c400318e483d6f2012c00272,
0x33cbd34f248c9c8444b1000b70c02d46673a09118ce34428a482e01214bd001a9388bd3e5aa2c49a,
0x6058072f2b190096b1ab139585803005e975c33f202fc7e0a42f400348f135cb1c003b0f439bfdad,
0x1366f5580e2f400c003b0f439bff515ac78208bd2df4e8043027d846001125d51cacb70009ac929b,
0xbc6f3712ce2910082adb37cb10004b2f4e2001aa1e46420ef17c5f08042e200a46b1caca8d300030,
0xc003b0f439bfd3ea6c300b5586bdad13ad872c972c4006a5aa0b4b7000b12dda9389aa34c6420c9a,
0xc40f900078208d36bc4e72f2424b4e25c9dd259359816388000b4436a0d3000c5a50b114cb2bc4b7,
0x4cc003bcdb3ae114b40010ccf545c704c9d6612800053389ad6b84334c691ad5180b092530c71f0e,
0x6bdad13878208e2d39fc190972774bd25935bb164b6fd20133480e92dadc85d09388008ba34b80ba,
0xe6ffd44e252cf987c82d09f67df24388008073c26aa1d08f900030561563e56bbc89023dccc9128,
0x2e6f098006a8f94c1c43449323c6a7c8d100351bce6a2694b3e747d3c27209f623cf9003000ec3d,
0x1607ac3e7063b09230000c032734570008c1545708826228b1389a93443012c4d0b443559a754453,
0x2c6f354096139c9122bd2509b784b10003a0d9ab7247a22896271767908f641d70582c524b10016c,
0x6ac481dabd7a89b281e116000c0302adb05c185600054158585a054002bac3c681a58ec63095444c,
0x160002c4580e8366ad527247a228962717661c094b664d20d6362113a11554c58002b654096139c9,
0x2318e1a069c27185444c1602809550555c90e809228962719961de47848f255d77b02c209495d816,
0x3e400a71831981669576208e2000651ec84594d100151c270cc370fadf102c400736ba115c6c430f,
0x160007eeaa4a2c743a03b2d072e0929bd823886922a078cd2138800358d88460c43928001a568c80,
0x60c927a9ee261300005812c4d558b1c2845c25cbaf32434718388761eb255d81660c92791fd7b898,
0x5553982e12420ba9922647d330011548a644e4004c04b105c64cc00696b968c480ddcdad84d55816,
0x4ec001d87ac35635d98e19863c2533c62b97b1e812c2c104a22289673549546b6058362359935809,
0x2046358d3d0004b0b041736bac6710c630f2318e1a70968a6b120637248a2589cad939234d6c6e0b,
0x133c62b7c284311709736bc0884d21c866b95679d760593060d951f8902517d760170bd4d4c000,
0x24ab7c2834c25a36087f229a67243d4c00015c584f53e4cd3bae7244c058000651ee654c5632193e,
0xc63152830f21c86639a67b176c24330dd52691c91f88a25977ab41705981524950b9e14cc00ae718,
0x7258e1a4091f896c25925dc15230004f5334cc001d87a691630dc666993b00130c7c350e1cdadf10,
0x691c9c6433208281f8962717d55415025924f800c7c350e1cdaeab76af10280230a025c3c8c555a4,
0x1a0aed3b4cc8c4c13e1987fc75a4799ed7a437c606b259cca869b2408c001a60f43c0ddcdae9b0,
0x4c0005ad751a88c0007b34665c2710c2b0cc3c580002615056bfc582307b994d1c4309c3f0ac3026,
0x729c97204b4fc004c1334fb2acb8221aaba5b4854fc0056cb15202a4f8000933e4cc000dc360d15b,
0x60c4a58816cce5736904452d183cd739205910ce96800b2adb35e57000ed3a6db50000994a125d3f,
0x60c92968001608c054114fc7d1e564186f2969304cf2e4f93f001c9a4c30728a1291f77d867249a5,
0x21b16b1ecb43a68001e175c2fc61a5af72320ac75d90e05acb60c92994001dc7c7a976284a4059d7,
0x25eb94f4825da04358d78420a2acbeb7a0d43a04002cb3a50e3a2048c8d92ea0a810006318305976,
0xa82969a04000340fc3e5665a001304f9a0c803fcb83e106ba51d5957429bc86996a65291ee25268,
0x6c58324acb439208c2040016b5d46bc8b269a00056eb7054775d66500133810155ad751ae5a2c548,
0xc330dc3eb7c426500204726b808b1fc81c80ec3dc618c99668054cf579ad4f74ec59635b17618816,
0x9a07e1fc76055774ec0071ab7a20306813b4ec00aedea1f87f1d9a29e04d131c90dc48566680030a,
0xf83f68147104297602f6953d4a2c8b1d0ca5c0028497aedea1047e1fdc85de5a0566a0013b285ea,
0x1a6971f9770565a7271f720e2681a60f4e2000431144d0c1575667b3883d3e53d388007aab829034,
0xa5d7760920bd836953d3e6c83650c8c0ed81e03844be38800358d73621194ced3e4009a98ca89e6,
0x838f900056bfd8a2693f997098113b388761e9eaae1e95b176be8a1290340fa5a0fc691018c68147,
0x4110c456b422725335355d4fcf929092b013f0010e40a30824b42b8d99153f002dd8d0e6364e4,
0x4cc3f5342b574f93a4d2366332d0ae914f9000a424a04725c80e728810004cc3e0fd4db06c00ae04,
0x2348ca3332a97000d635cd28100043902824d98ca333293f0018ca8b4ec5853a713f811cab16fc,
0x14eb3c5a974fcd9432dd825013e40072ac5bf133ca83f534220aefb57416aa80081297364e434aa1,
0x2913f72834cbab20004110c457013f000f928497a8482aa841115c84cf2a5355d08829beec4bc816,
0x310b43daeab9ee9354d5000f64d938bb6674e8f6000d9390dc82ab60018ad449a3e4781f16414df7,
0x7109ab15fdaa82f0ac772027c5815d3e40daa18c14c97a7ea1a5d4b358d7c4e1091d0146caa826de,
0x26897630f9000a12918375c923d8006a822725330f83fcb94d354a1292be2698cb040d0ad5d35400,
0xbf894a7c82812338d0e9408d28f4ae2b800296b467c82812a18ce34244e940a3d348ae4d800af9d7,
0x38d500015acaffc02b63544110c456a5b8089c94cd4d574290380dbcafb14c6b3d8f94da98acc2f,
0xd39c825d36002fcb15ca4cf2a0fa5a0fd4d0880c0bc2b5855e058f90004110c4557dad089c95865a,
0x8afb354003e44110c453555f4d96108830ca9a9bc9d5c0053bfd6362b4e25cf9000160397662a5a,
0xa983e1084314dc9a38220c5aa6c7001aeff590ae000f92698a7e6ffc01c410443114d557da92080e,
0x2e4003651134938000d6360d28460c30d36001ac6a8373e400089ac6a83d35400c2b092b8d5292f8,
0x725c64cca125efcb14f90954d0bc2b5741205961598824e2973593634ab129d4b8223e824b92fe0f,
0x4ccd5088257194d284970b4290b2f65855105ab34da97364e034a0d318d2001ac6a0b70dcd5000d5,
0x358d9a5d3800136a5cd8b7211910b44d800380c683536001c97204b3e400349c90884b34dad34800,
0x1f06b14cb934882d38a125cf94ccd5088256e9b2bec2b0b4295755954416acd384da10829092e400,
0x56cd24d800bfc0c02b00355c94cd5b34909000222ddaa5204d35400545480a8d20018ad45755ac9a,
0x3015230d5001337244d728a1292880c5c7295f7804682e4002b9092e415045364cdc93543b2b800,
0x825012300008b2a4e83d0c5a9a38424e800580cf101ad7234e25d3a0000a0448c424002e5362e400,
0x101010018ad448c2693a7243e4c03fcb94d1f06a7dea77cd6d2931625c85a5ea14e1c13910c19210,
0xa68a57de011a0260008cbff00405c9089a910a8e531600a88c0003fcb94d1a87dbc96e0a80d5815d,
0x149ed804a5230000988922c8e63d91024e2154542b8d5424b923133724220ec4d6a5ca108a4a3831,
0xa88ae001622318b2849e280277d9901e46420c165988c000a42308e09df77c89a23000a6afa17c60,
0x2145f5d08c0007d1756dae0512b8002b88c0c6f2a385a16c50239ed2300011040109c86e09e1a87d,
0x230002bb30288ae0019c6509d27d997e07d1816e5b00d2b8007243b135ca2308923d87290272ba02,
0x135a04e8005b174bfc51159010009c28994388002248b2398f2e4002308a22f4d61cae1685b141ed,
0x4f57a7db27230001685b14061159edbfcb95900956c004e90116850ae83b135a04e80017c52ae83b,
0x1115e0013a56d0117c6014856ae9edbfc3b1348922c8e2e6f35af2e685caae19102415230a1170a4,
0x7a409171645d67b188151167c6803d230004045f1805215aba7b6ffa4c8b2e56b7a4090545c5827b,
0x5a16c5056c56995ed4eaffc24b94d809055754e800c2b092315e1685b1415b15aba7b6ff22cb9,
0x914e423000b2a2c35d8f0011241a45910cd58400411174521e57800cc8a1292017d867c79a51295b,
0xc26932248b238b95ad8abc9e9644090549a0c05c5913e5b43b1e1a15c95b5858f41117878bc32617,
0x2e58a7a4094ec769a9e6098004045f1807a7b56d22c5c7a5010008c4e90117c6014856996ba7b6ff,
0x9685607dd6779dd0c08c0027b114447794c07456000262305416056996ffc25011685b7b48922c8e,
0x98cd04e943509e3bb94434000bbef05153a0013a9765b495250013c4be594e800759de7743040400,
0x674d8340004111747a27914ca396cb888c034248674d849c00251253cd3749cf74a6699893c984a8,
0xb15464f57a05afb341273a227814fc34000b2ede3f52700127b28fb3f0fd89e453a0e5888c034248,
0x4ac55e93d4ec00a394f0813a0003b0f5b94a4005dc0c0548c9e01e07c19404369dd4f0c96106efc,
0x85010d8376e53b0013c9edb90cd3c0001f406c40d93d9dd7a0c812bf13c001294e8310c1b9bf01f,
0xc40a1c630f4e1ee7909b4ed773400c0548c9e01f065016b0361227723000c240a0470b4ed3ca393a,
0x4aa280d3430b96b0905577340009e12904559340007b48922c8e2e5e9644091f8761fd6979865,
0xc8336c5440001e07de11343b6a943001425601e07dd85080008021761420000c0565a4e9ac0dd3c,
0x1b56dd20c8336c56b000310c1b156c007b9e426d4500144290936458723944001420601b50d4d,
0x14c698728c8a611a000289a2c8a068000801e56019000180641a56018001b16b043114417819f,
0x7e400515ec23e892299002d764f4786ade300055151af6c80002411ce68cbe09a26c5461dee23da1,
0x2670580301c76ff7e00025491c69e37e6f29c48f1fc80791b76a600c193dc16ffc05e3000691aded,
0x8d08fa258b25a5900187608172599a5fd8505a34001e3c69875fc17810007e6711fc80b09a97e306,
0x3a0e635a11974002548f7b28975c8a6400d4f5b06ac2c1f1495d81696c007b5e52689926deb20a04,
0x99c003f0fd3ea088263f42cc48b6630012d99348358fc3623f844b0984007b2346680d4f52d99348,
0x8490b2e9a98987e98c003be648fcb098c0018d3d59ef1bfc771f8b7c0705c1e6735a632dc00b1b08,
0x6181728e04348b72dc002187c6ae5d0017d5fe5d26e612de63b274848cef81cb7000d63f0fd98e0b,
0x834c42dc0005d7d5fc7e05af86a553810fd35e0a4210b94a2d3bcef002c64210b8d6073be0400187,
0x2dc002dc8a26af5611851dca3a50ef606ff03c0d5f55366c7e6a701c170799cfd35e0a4210b94a2d,
0x10b91d153a1aa664ef269e3000b42da5442c0090647420ef00154554447e1459665d2dc9178e5b,
0x82d2340cbf901f80009523e8c75c155fde3d16cd48e37328bc80de3000d635de382e122fd23951e3,
0x745e5606ff0300e5fd9b7e0e93b65448d223120d6a9b01df017a30518f0799cfa8fa08371e300212,
0x10248a4091c0021a5d6c0458200078e046c1af1147a6ade300081219eb8100078d876208a26a94
]

private def ch_1_1 : List Nat := [
0x14578c9128f2426587622ff031e522a94745f8822fa5fced91daac0705c1e673f4fab523e371e3,
0x79564a8169c189abfc0c0288fc174d7ab011f9a92dc00200876da590009128e9f94800198676ddf8,
0x9a40004c1660e63002932f40b03551115e0767182659578c007884f121e16c8b7025e37e6f27e259,
0x930c09300084a0b484ba2fa4da28004810eb1e4c36289001540341753e635fc7a209e76f8981faf5,
0x500b5da690000e05976a9c001e88279c9831694a2920932a044cb38faa10020d83cc2a800094e4d,
0x9a6a12187a976f94a1e7a2603262072fe4c2fa03002a7621830500b5daa1002fd7b4099a6a1a9d83,
0x8207a045ed6ac1a20a04c572479c902628231694a292091c1a001e0767182654280c9023dee80c00,
0xc1c9199dd13f4fa8e63d370b7000b70f5aaca1a91345456156085e37e603120453481202d76bcd4f,
0x84a4269b2791e30001a2248b238b950a8ca399104421269b2791d3628a10dc3dbfe88c0435c15d7,
0x28810316590004b0b041741d0000375501780d7f1f25d21b146c1288f4007e65980c002248ea3991,
0xac800810829d672036b10002107d58aa8001f87f1d9fa9a4006a9a9bcc0b742f6209791dc7f79d7f,
0xac800b1f12ac40079df91fc669bda70b2b25c482ac6720340b03995a70919c8000280ccd5947a88a,
0x20979ac8001f87f5fd7b20ad8001ea2933561d86c240a28ef577048c2dd2c3f11ac4fa3f23f8ece3,
0x4310e8fa0b848bfb7800135dc74b0bc3f11ac4fa3f23f8ece3b6000038105584db61eaacb357a00a,
0xcd587c2411bd448b6283b85dca2920a81028f913a0c00c2f0fc46b13eade8363c8ecbf3320bb8400,
0x40800b92e64beb30004da2af76fa8929086ace8a002f4975dc0444da29be4804891e82b84007a8a4,
0x775d240a0b848be2fcba934be002a04390244ec78263c3b8cc5de3b044a465d28362b349ae8b952f,
0x4bc006b8825d97f0400f03196498002de72250a2740c5a52b2bcd769bd4f26c827e6831fae11168a,
0x9be8324272789432f55602c0d654bd0029c61f0902ed855a83001267e47f19af29bdea23e9da700a,
0x296f5e482a0c004bdacbd1dc7e7281366f5580b4bc00114414bc8a2f5e7288987652f001f919af2,
0x26c95115e5bcdd9293356180a28e592f8007e47f19af29bda70b283a72f424490115e09ca830000b,
0xbd09124045782729640079d4526c95bcdd04bef4cd445766590000b04d574bc002f92fa0de76b145,
0x5dd431f8a47a8bd00090251429c8007e47f198bdbca9c2288f7a8bd002597e466bca6f69c2c4be9c,
0xb7a3c834ee2f400b1ecb43a8a000bd4bcbd0004b105dca0c00bd045104bd79f2922a7260c0e04156,
0x2f800798be966832f6f39bd4f7e41379ef4ca6722604560e63a515613543775d2291ea1f977a28fa,
0x5d9f9ac98298c8a559ea50f35acc009c9ee23f3550ab2001dc5444d96400c270b7704d5581202d76,
0x5c594032b3002832fab3b6272ac9f9bc97123c0c7a994228be00182a848a559ea50f35b60009bd4f,
0x9d8007e4665c676b78fd3ea13850dc84c00b22c6372de00095246b3cd48f75ed800145791f926a6f,
0x2289aa51567aaf313735041e206845a06135fe7e91e0b848bab22263f6d8002473b647000df3723e,
0x2f40053d7604ede0000b029795c414c69f9664a47bad8002d8105d0a209523eb3acc00b618260ea1,
0x512f0d439770be24493c68be00187680a42f8006a9a92f47ac34762fab3b780a5e52f74095246d8,
0xbd077acc0002c0a2f92f6825d5e4801dd7f6b0108f5882f8000d03554da00009223d906348a4bc00,
0x393080db174156135e2746083e97f9da4782cbe0009223dd7a2035b7800609832281003930682f5,
0x561510e4440d156bf603a85ae21b4e06800bff01c1706c1de479667358becd41ab798260eb322810,
0x291ea966b3545dc0ec1a000340d5dd5583bacc00a8416bf259116fd1dc86a2928be6590001a50de1,
0x499c01fc1a000801dd2679ae200324269e0790a4b8400546f40ec36772f52687779659001812681a,
0xa870d0f5e6209266b5f91fdb568000609832281a026590d03568155bd6a105844b85dd0f6e27b482,
0x9743d0ede576c9868000681dc0f43b55812a865d7b482499ad1987f5929d0252600034acf0b77412,
0x498350e5dc498004988a61c090517668034c2f0d798826b6596b9e72dca2498007e47f9c659001dc,
0x6bdd01e9e66ac820d0457aef6b8603049877b1ae0263d26c1a002a15b1767e414c6945664a468000,
0x6816c5d9f9c694524e3d002046bdab1e9a000034c2f0d799e780f1d7ad260001ac2526c91a0811b0,
0x25ad96659003242563da7434a854580ded7af1d8f400cd6dea8400682885b08f7e545a7400c2526,
0x23c3d0e43b7b9db7e48a5b1ea9747f7b5adc76a1002b27e5f8965517703ba74000d03580ded5931d,
0x244b7032fe1a46b189e6231c0a7c782f4002f4be06a3d9ca9dc26a1498927b9f9965f806800751dc,
0x110bd0d32a2f926511ea1f8764f177028114e8bd001e3269d3498001a47f7a4be001d6755e329724,
0x2f4000d837c05516b2ff044761dd752f4000688922c8e2e6f26468e024bd7528878c11a301a00040,
0x2f46b1887f591a9bff012f4002f70bcab091f8765dd3c2f4002f5a91f8766b13c1217d5de5d02a77,
0x9d42c035564e8006a5af810875b1e5bff06c0705498002248b238b9286f264409791eac189ac1501,
0x240a5495103599229ea84ca0269434f0004e963965a04e800bff01c1706791e523e0321ef10d9b0,
0x548354f0000240c61efe9c8954e8007e6f27e1261fd3a6aa6f69c2c4f045780a0271ea4980068171,
0x47e264e800358fd82e12898ba7e00010445781e30008f4bdd375c0d0d5527540061d9923c0d74dd7,
0x2589c791e52dd9f6c47c1dd3a5e567c693c755e35495103e611367e18de26b9397e2c6b2607d20ba,
0x1525240f5fefe9f89b255e5744777552247d12899220013c7e0ed9524029dd500235d213c0008a,
0xbfa7e55b1a135434889b91de582e121dcba7e2c84880012c2c785e2515220280bc692f5fcc5041d5,
0x281e47b9eac1894c14c5c04106a57d1f922000b767db1755d77812223c907b922000c5a5010a9d7f,
0x593a002ff4e9225fcb778db1488002809f791eec1894c14c561301038096a841116955fc0068122,
0x7e17f0013a314165fef3605e50d8091def54e8002689b666340257f0008f2568c75efe0b0155258d,
0x5db1a5495113543789454e88a25af3794361dd7f23c9596e8cbf8152dc0061e6102463555ae23539,
0xa9c774e841116951dc006adac18ef612c2c775d21213a000761ddaf7ac631dc002dd9f6c5e368163,
0x7a894610c5a50091ddaa779b10dc1a0007768204c2dafbe7091d87e4a177b2e97438e58347700163,
0x320cdb11dc0024c947b820000200794c07800066aa6c81ac4318c3cbd499222dca027c9c515ee,
0x286b479c7a2dc00081e278489238b92954524591025ec2849a539e7628101e2b4084000841f5301f,
0x201af590671f80056c770856b2248b238b974409534364cd470300a2dd447a8761f97708400514a5,
0x2f80022c8e2faa82f8002f5672f4006a5a7199220007f1987a9b1a76a0342f40021c67590b70007f,
0x4e800b424338533001e47949324a0878126001639baffc0705c1b077926723cfb3f4be7e61d860dc,
0x7e526c1b05c06ff2dd646c2080c14d78893251ea22896a28d63ecfc4ea4b86a092cd260010743a0b,
0xc15dd03b062457c7908d35c933ecef234001fc66bc4bd024be1e9a80d52622dea7a492209e82f400,
0x22c8e2e4fb3f6f8916b606800205ad0d43923604c54917708d0008922cb9024b7bfc0c02b014c149,
0x1ac627a569170210001a06c1e07db2085222f5af21c67bc48d58e6ebff01c1706c1de47966724c8f,
0x178002248b238b902421bcaa806c5f1801e07de91707f5a4677043b5314d11148028115d46900069,
0x904d72dc001a5f9179ed200607a5715b08a0240c0298738b4d7908fbc9f206c662f88d0005e17d74,
0x240c0298738b4d7908f24af26401b0381e679d92f5063ed3c2f4002dcdc3761c87664334bd002c6,
0x2f89a791f22908d002c1b14a42f8002f48922c8e2e6a8024212f4007e45e5d16c7b45c21de95c48a,
0x4f0bd00050144525d0500008d2f45f181ed2248b238b97a5910245c1fc215a6f219c1b0781f6e032,
0x22c090300a61ce2d35e423c92bc99006c0e0799ebec319f84a780bd2dcdc3761d9911f2dc00418fb,
0x1e65b7102870f4ecbe000b71685b231ed22cb97a4091717d030155d4b70005e5d16c171e95c48a,
0x5a854111eb42452f0e485d22001e1be1f60c4300441595f18bf27c41117632d1878e63a4e4938e9,
0x285e17d8310c0929fe632f800404e908284488e9000f15f8f100011055306e32e0c961a06fc63f18,
0x98c9524995b000d129462f800bc81b0781f2f945268a4285f2798761d8002f87a1e17a3c4153a4a4,
0x290a1798785e8be06542a328eb089a0444a628f6038be0001b07ac2be0310c0110567c9fefe0ec16,
0x5dd7c1e0f600011055774c0786e32e753183a6973f4d89164f934b43d800391128b229884bc3a400,
0x9fd8f05afb411179124589cc8068005d57e0300a039775f07848800066aaa39d6a34f65d40c0280d,
0x7b48922c8e2e5e96440917076230be514f606c1e07d0148811055774c0786e32e5e8e91203258536,
0x1e000405306e32e584e94d98f1dafb39e29814d71d800411179124589cc81d80006850234b717c60,
0x2dc00066aabc9b7224557b48d0001b0781f1e0526c878001ed2248b23aa51d89a2958abf80e0c6fb,
0x6c851001695f57a1848d06c780781f2dc526c852001ed224a1cd6c295df60c50424a7c60d1739e1e,
0xc149a29707bfa67358d7c6e0a0640006c1e07c517b48b7a45c6b5a94c039709dd0cca5bf87800051,
0xc1e67358d782a0e42051000521e019aa88d144617b5642248b23affa39e96445c6b5a912930c05dd,
0x62a9a111362dec6b28dc47904914b7000fc3ecfd87a42374b7001ad6a4384c0391f9ddbfc9ac0705,
0x6a5b20e021001ed2248b239e9644510845c1a48d5a57a6e01b0cc6707dc12dc76804a408400268a5,
0x775912681f0008719ded5a4b90241f0001d07c1d00054141ad6a5b20e01e0001c0781c00021141ad,
0x9c09c27c1b776b474495064007b4782e48d02461065645f00e0640007d775ec7d039ed2248b2398a,
0x5240e064004c5e57addc2641f002c2bec1f064877b48b2e5e9024211f97c03819000191a8861f5e6,
0x2e41f1a8865d16c21410bec6900009354510013006468217335d08607c8922c8e646f27749a06d8a,
0x6a5af0e4351a4191d81f2e409424190006a2187d5d16c2140a02ec2799732809c27c136607600051,
0x2987b09f2af8ae2403d21efe064007b48b2e5e902451171095a4613c421148210006817869001ad,
0x79b10c3f0b085ed5a4b9024510006097421000191a4211a87d17460799e95c56c2288b2589c02451,
0x9b27106c1f002930ec52bdc8a148009bda706c76000390d1aebd47f148006a01f06e739bc3b07c00,
0x14800229dd26b24a6de82548079c78002a5a7890148005a4092e531795eb07c990d0527748a26269,
0x2c7607e5dc2c34c3f10c46b11f83b1e2a514889064009b67306c7e002f7148fc79e033ee19878e1,
0x2509f6705f0008923991148005d16d1470907c00141b20780007819344651ec84c256814468ccc5f,
0x17d660400e1d83b0f73817c00b089c27dddad186254760030902b0b6a1ac06cfa0f554beec203ece,
0x17c001d85f22878beec27741027eb4a7c9517c000ec3d6b30bc25660400ece07800037ca9ac1d800,
0x2105f171e92589cb0abebe25742ac6b4cd707c006a5af2053dbff01c1706c1e6717c877948923aa8,
0x22c8e2e4a17a4095a5645a85cbfda96bf0120705beb06c1e673f6d437cdc9164f2d8a6858190001f,
0x5a3091441a0000100803010050180702088098180681c074191e46420c1e79b10c3c1f1a88c7b489,
0x1e6c430f068721b9af6ade92130b0d43422c96271b0c25bb0c1e3135662749e559930581f00165,
0x28a9e7849517c006018a2405c00129770a5c91a014400c430fc2c215a409050b96809d2789764c26,
0x1c47359568c242679c51c2c350d30f6bb110f6b13585f774a526c95bc5813ea0941ce38e81f0008a,
0x60451b1ce3d22378be0f2fc5100095251e11d800bc5813ea0938e408e8bc2fe0f14400c06ff07c75,
0x53c1104cb9616941449b775e1770a4c2d97c3f11ac4fa362094323e938cc328b443a1ebf06814400,
0x1e1033ea0d83ea081ce11a3331e0008263e900c11e0004860fa80e7849721a05f0005f1daf1a781b,
0x1da7256c510002679c511e0959c81b0c5a8519ae10026002f1a781b2295053c4a045ae2e585a505f,
0x7a4842708b259b076445068005956806b09208750980a02d7b5c8101a051a79852281a0012f7b895,
0x5c0175892dd2a644f0d88321130826001af6ac8478db007c000701d07b0307c1a1c8731b9af6ade6,
0x2740907c2b0bdcbc704e098581aaf895d7036817c59604f03a3af02832ff30550871041e00067df9,
0xb293c4111cb487e000581a9af8073024479c09c5bfc4e13d467302b1a8000e43d73079002f161987,
0x2001f1fc1f0009d24993aec1615d56200001e59f72c95241f975d895b87e358d835e11b490b1fc00,
0xae9667a7102708a22c96c3ded1e06a07f02716ffc71b0aec4e2488f569900581f000390ec3dc02ff,
0x7f09c200006a1ac0bc7f0006f1d5fc7ee0127078001c57104e15d501a800c0e65c25651c8731b9e6,
0xe1cc20400bff00715c41384f15c45561ac1346fbedf004095a6881000781ff0ac25651cc6e7ee01,
0xc118620b02bfc8313c2f72dcd5184a2080052dcc15c49540830003a0f03877c8200081c906a1703c,
0x4f0bda81055f20cd78411d2a0ab95609438830029739113432108da092bc8300081c189726c9a,
0x104850009c27ca0208892e452294092698abfc0c02b00595667106e039f0245383e4837329a12482,
0xc2b095988772c8b238b91493872009269477100e20c8200041125c45189a03810668870014b731c7,
0xc69a239c5cf16ec593c4710643e1a20c007304f0c5e075c8920c00209ef2449524c8513c3c0bda8,
0x5b9871bb16026714f11c4190f868850007920c2b1244bbc5a851b0abff09c0966c10870430623dd3,
0xc15820c00cf0856b06f7c08a61c095c31605d3c9791c36ed59c0c141a1c21400c2b2b0ff0922965,
0x20af8b088324499c90a37beff6189ec008a205c42243074c8100083254a526ef10ac2f72c4e2144d,
0xa7081000912672428eff61b00229c46109e02a9c1fc0007c55151b2200811d4731fd65c2b0907c00,
0x72b0959473d19fb27085000551ca655970920c00bc42e0ac81200741c1ae2080015058996bbc249e,
0x7f09c204001fc87204826af0ac2565a70731ba017f09c1fc002488515058aec8700080d3dab11f0a,
0x6d96e05d600ef437150445c829913c8fcbc29e4921c003ad0f86882000806af0ac2565a70731ba01,
0x58343231062088d002642f2498e900230006adb0c28420fb095969c1cc6e6edf02288b2709661c27,
0x9c0a64f08cb3e5429c81000eb36d06b561c304a60030a0fb2bc248a2896561c731b809cf17055417,
0x2848a259cb61c4e0242609800204870adcc2949b72c4e235ac1bc757c1f1228a21ad870257005e5e,
0xad895b9cc72c951f8d6360d7846d242c58002f10b88115058995b1aedb0c246f1d42ba71667c09c,
0x7307e0005416265aedb0c249323d651cc6eae9e9799666908a22c9611c3e11990a2ded67da80386b,
0xe02b23d4a51809bfc0c03b0266afea6b032688ed019b5baf2c593c4191c43e1a204006ada813c2b,
0xc1dca7208f21c316da8e09c8e21c00a688ecf19b3f96ebcb1641b08904e48ce32450870004f731ce,
0xcf0febc90643ed140209368ad854ad0008e2e690a680c2340052946026ff0300ec099ac0f042289a,
0x6400e0595a204002845271c9a10835234810007e1083e205b06ec7921c2e7388f2b4522349a1f800,
0xb9a89b042024872248b239c9a38311f80072c35715462680e66487001cc7388f205cd1e44a7149a,
0x72a6c2288b38809030875184f1e5bb068006ada82002e0ac9573080001651cc6e59a012547e20447,
0x7b026001b0185b65b46e07c000681f34c831fc2616080c28420fb095947e1cc6e52c9424d660b885,
0x1fc0013c3c0bdcb71449c1946bff02c0f041f8006c0d1185af5b4471cc6e07dbb0c4580007415463,
0x12950214007247622987204001044b15d52349cd05c4c120763e58722880001abc2b0916041115cb,
0x5c8572481228960b9876494924015a1d4a21f4a4f31b35e4921c0048d1f8b62a2d9163bc8700039,
0x812b9c257d5d061202bb21dcd0e43121702bfc7f00033120870d440c0950bfc87002f4548d22800f,
0x7b0321c00bc9d6a38531884712b03996bac0b091ceff5dd4f054800007e1fc74154631c826c0e65,
0x840c32b8000cc48a39c9128ad000390ddc921c0021e8e20040295ab098800002a0c547726ff11f02,
0xc09c953b0311c0e1545414f045b96da8aa4c187328464712c24e0942b8d8476388d9152000083211,
0x5b706c1ca4c586e71138a5f087f0ae44e2e29636414c890887000872b4800bc4951e84a3aff02831,
0x29303995eac0b091baff5dd4f0547f0002a0c54753aff0280ec0af657f031c0711905414f04b096e,
0x6b043c0871bfeba7a54f1346e0567c200001fc8922c8e2e45202480720471203721ef275c6114c62,
0x1e1ab9c09526c4e31550562940280b11970aad57c58644f0ae47080000892e6f218453189b1c0eb9,
0x1bc66188786ac9526cc5712942b91c4f0d82a8a85c16e8fc092933921c00201cbcadac19c6f19862,
0x38165688000087294ad6b1ae56f0a1c071aeb097f0535b46e21c0019c661e0ad001cbcac571dc67,
0x2b5ab2949526dcb6044e025605c017200002008719464ae6f66b5ae1543e2b5ab2949572c573144e,
0xc270a6ac3a1396021c004c087111600e83b6ec87001ab4d83a21c0072080c00360d2ff6b0671bc62,
0x6b416d0efb23104208be0012d4f0d6360ae2dc006b99f190b4000671bc7519862cc1870257005c87,
0x580a6190b75884d132c220000bd9ad03550518a6232549010029800114440fd605714a554b7192f6,
0x5884db09c6270a027d9821c00730802288b2889872cb419c6f1d46618887cc1870257005cbe6ac4e,
0x2b864298008721a304b4000a4710571344c9c2747180a04c9f660a6000095c14a05c0d1196f190b7,
0xc0b03c1306c1dc521ca65c16e028870000d6648a2999bc5b084f11c2d0b641a2ebca7023c0a32d6f,
0x32d882b1b4b6ed7390a60021b8392c2b0002d223830ac298006b1ab1bc75198620e0490ad46532ff,
0x2d000024a6035466042b23c936c1f6190a600199228a47260266f164f10f2991c07db0418647d88f,
0x1c57103f2994abd6715702b229bb6c1af1916f058b461d8305ca05834323104208820008f24df6,
0xadaf0fb322d18731417d34820016f664092d8002289a7f0a6001b06c42b2b54626c9a03c0d6688c,
0x10440c248c2d96e5b4731b88220800184626c4b600054194666988c0008223064298b60355a51816,
0x1042c3e5ab534361248d21c001b86f5b5acc270a2dc007d1f5190a5269b00e0492348700087c2835,
0x200be208551ca655b7091fc002088922cb91488702482000622d9ac104be002f22ddf521ca526832,
0x19173c5b088bd0f41a302b11421c006b1ab2b4381242b2449928dcf20800154729956dc24800007f,
0x25c997ec82001c42489e799fbcd58260ea2c90a322889bfc0e73dc580a94c082b0ff0407db072707,
0x234002b5fc7ec8a2709d8058664454242bd2300025c997ec8700082c283510440c248c5b96d1cc87,
0x2b800470d837a2f32c0086a1c880c0320007104510dc50795f224a5c5af2237088b90543a1a9091b,
0x278a460ea222694716020fc452b8d8378cb8bc1f6c0cd418648e5732b0af07c00832102b90d191ad,
0xc5b088b9053224246c1f0030ac256e5b47321c8c2472428eff03586c030222b0361054c1009c1c8d,
0x198ad21c91c90a3bfd86c030222b03613040240c02b075baf49c1360349e71032130570a55f22684,
0x7148922c8e2e6f26280a5b96da88d8378731b89e8b9fc7110524642a111b0a4002dc8207dac6ac75,
0x2256d5c9cd02c3151e73231172aa308dce30a40088a283848c001ab6bf0a10f09160820004f0f02f,
0xa5ab20b0a15065c25b05b96d36073b2aba7992027acb0a40013c3c0bd1d0a497264872b5f31c473,
0x349e2445453702712843204cc10494170757f168bb08208006ac8216054116ba7a43d22dc520800,
0x7e8ac001c52248e2e58a0288d0016e5b4731b8872084f0f02f7148922c8e2e6f262aa27d5e9026ff,
0x1504f0f02f2370625c9921f04718ad1c473c0831bfc859cd476b44d024472b2827289207c0022898,
0x2415969c90f43153d5010882002940a4ee930ce2ce400f00084aa00a4002001f0a482c270a995ab,
0x17ca4135560599705e893b2869390331e400f00002415969597243d2b0002dabb248a460c100f0b9,
0x5dc8211443105ae0f02024890a298c3580f360292b24c2e5217343c00183040ac2e6940f05773429,
0x2bc0cc905c2088e114ae208002e4ae0cc48111552bc00715cd0f4ae00097265e6adde71c473ca498,
0x2cc5c2b88e208002489e6088222882002bb7b845172f4274b300300c08af001e6adde71c473ca577,
0x270947a8c51b8105dc3c0007f07c6114c62c0e65c243c2beff20abd2f85c6b89d1c5e607c00209ee,
0x2099f281ee0f03c0008b2e4a17a80c1b977208002789d7b85cbff010f08b2e5ea0306e5dc7f001d9,
0x3c194616bd6d1c83c001b1114416b8717987f0f0b3780892398a0f0002809f7b85c2cc00bff01,
0x214be000351015a2dc0019c666bc67001ac0f309c2f0fc41e61c4736b8be0d4411017202c125683c,
0x1c9745c88602c122f8cb331ec8105c238cd0009e277493300079c5c1d88e741eb2df24770cb00031,
0x55153331ec810905f58105cd3001e1c91ec1d8a56056b811a17897d12017550d300065184646bdad,
0x1755048764a23169417c293c103900d5003102cf0fc2dab18c7234c3d0c4bea1e8f2241176448,
0x84000f431a1d4f24011606803557d21a08085b07670b28b0f31711a505fac4294a0fa5523e44cdc,
0x8400749e2288c5a502940c215f4f03ba4008400218216c30bc3f11ac528551138f8bf8e8e333a0c,
0xc442953e806fab140d133f23e2fe3a38cce8eca4bf24e408bf000dc1d9815ac0908448821545f417,
0x36d178dcbf0010348523900dc000c5a502917d039023c38ccb000cb785dc28b0b315ddc3e940d048,
0x79c711cc5c238217af242fc769c831084006056b024142fc3da00d55eccb228a2bddd937029230d6,
0xc430fc2dab18c725ec0f0415431448271d908400799e71c4735ec0f0415431448289d92fc0034de6,
0x2417551520d048764b3002ff0300f04301550c51209c764bf0030933421bfc0a02f012e4515acbf,
0x5e37901543e834a007f000b31c8731b9ab6bc587a465114412707f7807f0016d5dc615acbf604b3,
0x185af5b4722fc00254769c8312cc001fde679f2960ef41c4732296d5de94184100a56b604f03b809,
0x6ac5878c3c0003c084bf32c7f2cc207b892099ab161e3084002248e2e58a2080c799771cccb00065,
0x40ec3b94f94cea1fc0078db01c977041502f8447807f001ee098a06ac5878c58000b3081e725c26,
0x97258c5a505826c7f27ca0611ea1b9770401553c370f5dd160007843d1fdab549a018c725f429,
0x60c711cc9b262940a5773b8101fd4f054cd31d138de40a08fa0f0008fa33934a8334000dc3d7747f,
0xa38d0160000f1ac6c4416b8701c4877999f27ca00818626af9b1128b2acb4803c0003c5ac58799e7,
0xf000284827a9011b8485dd5905482001ac6c445105ae1c07129af921de6b106ec40a156c4dc3d01,
0x2e47f0240a0454f56433160000f08922c8e2e4520249a1607f209e679c732cd7760c100554f56433,
0x3540061efd29086bf1974a086001dda085f40ccd900c734c00121dda08dc340000281153c870008b,
0x44ccd3b85f5f57b749e17700b05903c2d4fc3f11ac486354a4bdcfc8ee3f38c5f002fc65d023624e,
0x680631c8265f4b35acc521e94041840a49f341e1780be0a400799e71c4732cd6b316940a487340d3,
0x1c45f194612ff336b40b058be741dc2dc5f0003cc245f17c002609679c860007f17f1025f0fc2dab,
0x100415c80b0495a17c001fc293409779cb33145f0a4000f3090a42900065185af1ca045d0d0001e6,
0x26de77b826281ab6c1e3098006b05f0f1b1c2441c2daec3c71c41e617c0019461190bf6bdad1c835,
0x681f0701d6cb0319c212185f098bf0f0293409906800148582683c0003c098521609a098000a499,
0x84001a5e607ded22c8e2e4a17a4091b969184645c96dd243c07c0016c605d072211b77043107c00,
0x7a4260008922c8e2e452024266280a084cb2846f7a8210003c2687f084a1209ea1bc26001e6a885a,
0x888b830058081253cd374ca5f160006764836058002c989cfc0840007c2107c001785a0a4001bc75,
0x5dccb0301525e5a4e1a26e43653d5906c3258546b16fc18d7a05afb5f8213a127b2cfd3f0fb914e5,
0x6e43656561084e73362c440c62301f001ee295011600a0465a6e43653d590cac5bf0630497a16000,
0x7a46e175ed2248e2e452284095a41f1606518464bc9725b40bd27090449a25e65be17e405ecc2c94,
0x4d0c296546030fc58000212408f7b821001917609d0c1996f1c30344a625e00543f9e42100026,
0x16000b05e108466598586f2c5d308f665d803589055307643f4d85ab2adc36021000e7411179185a,
0xa59601105e001d90fc446f15a210167d9661905e001bb6e9e20fc5a000161696295c4a199cc9ac1b,
0xec630003f110456d9bcbe8312109dd099906c0d531460ec5f00191bc89d0c4306640d648151783b,
0x410c8360e64f2363381f000d1198215989505858bf08f084002474cb048417c001785f1780076696,
0x7c8a22c96271ed16c60175745c4720273961d6e1686317a700c43017d9903592055369e421cc257,
0xc0cf6f03b211c40849e084001184733c580033095c79a471c7108fbc831410cf731174524608400,
0x284267a58a0246e2696d5957780461056689a821001ed16c601756d5c5e90248a25987648586d831,
0x595ed184b9aec091371c9ec1f000741c0832006116ded284cbaec9712eb9168000848922c8e2e452,
0x8b2e4a17a4091b85d5b565186bb1371c9ec210001f070af996babff0916821270a07a46e1756d,
0x545a1783a1aa912784f1399958a7e518160ad66730ad2541a00136a584413d60178001371ca585a,
0x41114b401f0001a143030a5e6c430f07c1d2be65aeaffc24217b45b1805d5c5e90248a2589c61d92,
0xc0de97b4af1f6ffaeda423c9224c4862eb969896214747e59207eca35e5441912b4241890bb07c00,
0xcf02713db017800174922d05d001c4c1b042beff08498738482f8316d45d001fc7289b121ce08400,
0xb70640006018ce7b7c5f48c60003453fcd648e0e9451618c00360e6d14600022b891163064b17c00,
0x19eec1952a3cc664d135998670012b3dc664d135998670025c958f21980098a604d4f81940039ce6,
0x9b16abfc155417c109521809119067b7edc48cd88c23831060000ee45cda47a4b838c030e3829e14,
0x6c5685d04814da41800007c5515050174531789424d4b710211203113f0625b4d6c9bcc102e1f4af,
0x1d080000750a5b11e400120b319c67001edabc731a4006f0747b1ee24867000601d4730a6af1f47c,
0xbac844a884000d45048320c00bae5849084002ec9892e20c00b24d83f0fb87251940c7208006c1b1,
0x898ad001173f2ca230006518b0548f53efc208e63a2cb894d63f1123948450483bb12a4925621800,
0x39086000adb2a24360ab9d61d3ecab001122e0ad9461b2d4b5002ca890d82ae75875062e000328c9,
0x20d2a4925620c0021a7d058e82b49c388e5bb0834a9249588600254678e42b400034862709695192,
0x242f99c8bdb42d239860001ec2d650211412acd9219b42f0ca20d9e054e4d364920c00270e2396ec
]

private def ch_1_2 : List Nat := [
0x5f484001726d40e21483001871801c0741e1a47d1f0671e5e92005b5d1711cb4c6f1992308326095,
0x34c52449265497275da2b400bc8852400e314ad000791dcb3314840300e5ec86000be53dad0547a,
0xfdde2b4001e47712067bd4c52100c0397b19c002b47921848bd486000d11a3336b44a2b41b5180e,
0x7a5e8098730a48619cd11a3336b44a2b43106efe5180c03c10615962440f000850380d3155224492,
0x751cc7987dae578d11f57412b41518912482b779c4d3c9715595930d8b2237448860001c0741e,
0x8085e1f47c175b05c4c56044f1380ca500ebe9625cca3502114713c35ca89267617400140297a4ad,
0x6c0bc002ff2bf03c1054c19c4290b831492ce8b45a0532ec000400e5ecb8001e915454299fc710a4,
0x1203120eb82f05520c0031486120be729c824886001ae52c8521886000480c44f6d8bd0021f1a04f,
0x1506b075fc714a626c9961dce2d060000602280f2b45d1d4732ec8620db187daeccc4a0595a03c00,
0x2fc001405b5c486070b40334d389d92d000a4559d34152d000716bb2588f62c86000ad7a5b120055,
0x248b4001c521b06157046c0af0beff51cc0000791808a61cb46c4801d06b075c552c862585462f42,
0xa50992e084bd5793021283cc23b4b08f0c10012144ccd30000229872d0c00701d2cc1e6c0747b1ee,
0x6c1e8099ea69072278b83008484a0f5e4c23b4b08f0c40001c0741e6c1e8099ea1c89ecd492764c5,
0x1f0bf0c4b42b4c171706310c6157046c0af0beff51c0f001e87a8923180031587a1a942682e0bc1e,
0x71499249fd3040052cb471c79256012d0000701d078bf0018ec294bc3827cc31071cb40000fbf47d,
0x1a3330707b02c126b55a128c100055150bf63b0ac3b102d0c11f6fd120bd7282724cc1001b013c7e,
0x701d2fde9098732e0c82006756c84bf5591f0135e4130007b1a3336b4121295a32000305e9994c6,
0x61c1399455174751ccb86046720cbc6b9721281256813002fd1f47c1e55b31067000a61748d17400,
0x4d1359988d00231c4883000e7386df17e4b8c4aa17c0048523b7c670020f35a31c485d000ad304c5,
0x1f4275aa6c2500a045505f06717c63c92f920cd68391629d1892ce030e14234664acf41945f000f5,
0x9958ec285515050c3b10c44b40c45fbf5c51f7066c3040bcaf51eff17c0013c482f41e6c0bc14c2e,
0x44311e4802305b5d072d319904afc24c8fce59e6cc96b29333ec0f001675e5711881216c5114400,
0xcafc9f49323c82ce4e72ac96b29104ccfb17c000ec4d03f0904c8a61c5f0701d2fc691f47c14487,
0xd8875643218c00140292b6657b6fb2281c0747c16d871d9745c47202811b11bb244366648756412,
0x99811ccb818c001d8917aed81446304463001c6c28820030d9970b0701d1d9dc245ec1d0756c1bb,
0x1c074bf21c8a2709661c69ce451144007a1ea27887000820701d2ff0dc2ddc18d876208a269e9,
0x74bf6bf0d7ac72c2d7a7700bc905f00310230871a48a2d0002ff0e6388c00063c40519958ec3863,
0xc245f1f4632fc8c20b1017c00c36657b5ebc2c1d1a33302f24770cc25c630005f18c7a1f0b42081c,
0x2d000c905c64ddd0583652698a401b9d063b32cdb20c718c00358d83f4d7838e893a55928ba18c00,
0x7ac750a468ccc8a2789d25cbaae0af122ffaf45c304000701d2d32418ddd0fcba0000d038c5a6091,
0x32400736ba2bc750a6ff1dcc8ae5ec242870d83869081130810009e275ee170c80007b1f6fd7b469,
0x61c691f0810701d7887678491665ec1d0757e6fb6ec0e648c9448b52acfcb2476002644f0e735e54,
0x1f187ca58b665ec6508f1d0757e6babed710701d03816055bbbf0365654f0c881000c121c8a27096,
0xc91876208a038107a4265ec7330400737192d4000701d787357a8a27b8741d6c42ac007a1eb2287d,
0x6d9bb6c06820400c0c76204c12ac7dbf469228b5075c6ae03f1d800771dd0fcb5000b52acab00091,
0x139465240e5eaae1cc9d7f284244cb0008a272af80873324007183f115c922987ca58b23dce0cc4f,
0x5400e0ad4934000118360fc486b41e0ac4e51949be81027e7eb087533800325c9118360fdad0782b,
0xf17c7615454140bf7348132c7d1f0ce7248a3401e6c04c03c000e84ebe9bd2744513032665ad,
0xfc48cbc325205c06dce2040017c76bdc8a775e83045f000721cdbb1d800154bf6edc91cc8abdc5f,
0x84002048abde961a4730fc7d1f2ba145515201b32c0021de97a07d1a0732789d25cc1bf57a9cf49,
0x170cd002002814b739886069426ef933ad6334e733400449118a610398ce002fb808592814b08581,
0x32c55150502fc8c079cdc243e11d510c8801f4c9084751cef75e8cdbfcbbc00bb000cd2789d25dce,
0x150506b5ae1d740bec590849c258c96487c0557108400085fc1f3245c6fa730cf27c9b648210005f,
0x2c70e168006f5bc138bb000bb075cd13c4e56160530320ac21725a3150c91f47c6f421000cb0fc55,
0x32c3f114bb144005454806ccb0005a2ec4817a6507f0916800150508045e247427d85e000301145a,
0x205e97a0871cc68ccc9e25cc13307d158cb158002289c61ef71c873144c91a454144001f47c16851,
0x298161d6996b84a1640080202278971d5c46b839204007289e2833a800bb1f46900081ae05a000bf,
0x1f0796c1b17f04e0af40be9ad5c49f27458031cc6489b14400204a052c9f7398762184164151717c,
0x2b4561545872c4b0adb0084002789d7f858000512b456168551508cc3b09c70690fc484d9481647d,
0x1e5b17f3405c4512ec4e0fd6071c0c2549b604510014d72c2b14400c4021146fda594d1f47c22887,
0x1d0556c55b3183d2b8c41600015874155b1ae048158006c04f13879be9fc28c56001e8154546c07e,
0xc0de909ab8318b12bc736b9880d2ff058845e434000511594d734586c02f1e5fc18324c02ff14400,
0x544b112c550795602c566b9c71d5fc2549b60434000bd11c533e6bf948560014d7342c0b55d6b454,
0x2c44e12c550795602c5111cf9aff24144006b9c71d5fc2549b604510007d1f05115d580d04e115c6,
0xcbc9056988058580009526d886040e04338158000cc48561c91103d5470904c13000571155871951,
0xc283f11309ae2f572960cd4540301567a025f0161d4b76b859001c7159fc1d4732f1ae5e9f512839,
0x2b434bf45104c59719c7160561d0551c9ae699e99f17a128391a32f568163154b2419ea8c1504c00,
0xd000ad434174ec486dc0d00039adcb74ca0d00007c571168b71c9007c0052c5eaea6507f0907c00,
0x2f90d06b19d6a20c64358d8840a929d184664b844e08508d1992b3d0650d0000d07d19d6a17464,
0x8ae158dca815c0020ee092cd6464aa84056000675a88335851384e792caa2a62b144009460e2a451,
0x838a929d1892ce030e14234664acf41941200034c90511f46bad457b805d158c20d0004692339521,
0xa2c5f6d8441289023e922c556c24541401e14c0b0488c0ba6cc44346c07d19d6a14483c90d6be464,
0x210165e413001e97b48a1f587a58b30cc48a2e0323dee04c0004c8a61ef7a58721cc1f0cc4813d58,
0xbddaf2287b7a0793068307c0004c751cc29bddaf2287b1e9e87a8c65adb0304a4621d07847f2e156,
0x1f47c61e960d1b06f34c16c3f6657132ddb02c112889864811000321168b76c900d0001d4730a5ae,
0x559ad0587a5e40f0007d1a2fd9cc3307c006ba831e61f1f673bf41b2d54c128130001307de97b48a,
0x78971f8110000f084120701d2fc111d072bdc8a2b5e97a0c104c7f07dea318a46216b784b82f884,
0x27096048331204f55017ac17b5f40d1e87cd045c27411000ae071d97883b04800bd487120472fcae,
0x331204fbd5545548a05c44ac17b5f4a22600d1e87cd0724751dc2403d12a806b42e048000448a,
0xb0ca2ac021484f08ded93f021002cdb68fc08400736650f44dc24866081f0001c1184c691b015413,
0x771ad128210008a07c34c2414c2d791e87c68021b0ddc080a36181f00329609ec7b8920d0001e87c,
0x4c1ec341fbd5e831985a5037610b828c212acc083e12308b032a3c04c00c2414995795af0b1e950,
0x1341f153042beff2f9ad11a719b05304400995a4aef092498260c8aa50c083e12308b032a3c07c00,
0x28c31300be83e126b5563a07a5e41100054079ad0bc495301200011048130742f1f8ae7370626431,
0x9cc330a831af14c7481d10091770cb25ccc04800046f722af512047049e87a8c629185a5184788b8,
0x5182a04c002e00d654210009e2749704f4904c000cc489c41f002c3af09c0747f2d29018c4004c00,
0x2c0d0ec216589c04800244a3611862283b00013c909128cb46188a04c0004ddcc2c351030908550,
0x1cc290447b1f468ccc1f048552fd707340d0c4be9c5ad11c120030d7aebc0701d6b6c3048132f8b8,
0x55150502fc131204f07daf14c2e9b013000ae737060c7042beff2f9ad11c2e9c66c14c1300075,
0x2287d1f1715e5f916c14044341c89c2581f2b81c789d90f411000331204f2edbb5504d114174d81f,
0x7c855181b0b8002e00b034216589c07c009c54a06c13001f96b84b87db17b47d04800048137a5ed,
0xa601665c9c772832dc33000297b47c16d710a400049715bc7a1f1ed7aebc1d4730ec1c6bac312839,
0x74833001715bc7a1f1af6b5eb1d0720ec1f0cdd206e739c436540407709c2758407c0024894bf817,
0x7dd83d08270014b2c96f058c560c9c0b8000a42e7341c075e207df96b8331f4687b41f001b10802c,
0x5682b050800b82e0007c1ad710cc006b84a12c396c5c51f706c10afbfd5a0502e09c818016f0ec16,
0x4fc4d251cb5595171c973301f0016f5c0170342e72c3b7f08a270a2389c7c270a0d0001284b0e546,
0x6c54b2c82700075d01f11171c2530e71f1009c0007c55150502fdcd09c750ce020d053d01f10c04b,
0x5aab040006b8300c8450b1c6bc7102508c7fefec244e0e14954010040006c54b2c830000276b84b,
0x33ad6b5ce709c00bedc60589c27ca0660270005359c7c09c101d740bedf1114937189c27dfc6603b,
0x71f09c2834002f57f2aca503b33ad6b5ce70c0000c8459c42712f1c6b70ec41c7288947f2aca503b,
0x5bd701f01703434bd43f0b89f6109452efe09c7504000719c70b8946b5ae0c0750b8002289c288e2,
0x2748cc3b090b8bc7396f5c05c0342e000321171c0b1517fd490e86a2e02e0017159c5309c0004171,
0x1d4736b82e05c4512dc6040002f16f5c1f705c0dd0830588b7129c605c000501660c300031025c9e,
0x1c671c12ca56f22aa3098906b830128395682700045c85c605c0015454140bf040271f33a8083b,
0x5aad05c007b5eb1d497276bd1702e0017159cb609c0005c270fc44bd67a2287cca5827adce24817,
0x4e4724b53cd28d88442e002652bf09bfc170b87d1f03321d791dc276b88a258851142c322ba52473,
0xb04b7849c21d981a0145bd49058140017159c127e4616b8875e42c2289c25814525e1548160eead,
0x3211414049711e9a06b43ba0c12000127e5dc6b83b741ec254120002e1e87c681ad7b43b2789d,
0x32c2e784ba2700b00039129da0b80002ddc0500b0003f1101304c000e44a2154606c140000b0840b,
0x3c0003c090441f043030a4170701d048272007a1f1af6b5ed7ac741c8680ed6f04c0b25c9e274cc,
0x1cc120009a25de87d055299fd1a0110018a712ffc0010000bf7a4877a06825f33bc8cc6281b03949,
0x2841162aff0300a0480f100410d5da03c00040af1042cc0d36524541300e07849bea8e1f0325e9c2,
0xbfc0c02813150bf719c90483e0fca407ac20ac751cd4e2e012001e97a0261cd7b2e02160c9104c00,
0x100410d4b79683fbea8e5187a1f02b0a9c27861f1cd4b5ca6307c00bfc0c028132ff042bc170018a,
0x39ac881a0531c120005507abf0f8120000f04b062681707c1d770b51003551e8e06c0f001c67243e,
0x52ea60553e57a4c360e6b2206814c705800c2b09630127a426ae07387c3f9697a9ed5e98d4b930d8,
0xa6855295f57f21f048000518a569462682b04816154a67d61f048007a4269947387f095e98c05983,
0x6b44c10d3604800070bf6b4871ec120000f12c3912afaa387a1f031048a10b81103c000480c02813,
0x1f0140000c028130c5ae1d5fc295c7a684204c00a3a8810813000a10458abfc0c028122bc10c0c54,
0xae0af11c37122ff6b5591e8155f41600055150bf6b41462813719c90f8130009a299f51cc535a568,
0x22c8e2e4522b40903c1204f037a5e8098736b8160701d6b47b1e9ea5f4a403015c928c7843102c00,
0x7a426994af1cda5c26ff9ec47348ac5dd7d1f00f00001008030100501807020880641a1b06d02c89,
0xbc3c048000280d0396e5e0531cd65034001f47c051feaa18a284a414c0a0340eb02526541200303,
0x299f51cc6814dfd594a1c2482044000f82d718a10441004000700120358a268a67d4781cc536fd65,
0x150110518a0300a4d8131015d048120028e5802a04c000458a0300a0353657440a39600a8110009a,
0x40000300a5dc0a0000f1c0711b5e90440f0001004b037a00f2beff6289771840968130540f00055,
0x61c90902573489238b9148095340f1b86f1b00a628100565a9e1b911c2f0f00a0027c5dc470bc3c,
0x30155403a03c10270966481100082aa709040001b87603c000040200c040140601c082201902c22,
0x8d555600961c11040721cc0fae83a13c5454034036016649103400abc1027096ce5775b46b04000,
0xbec3a13c545400c03834666012440e00001008030100501807020880640b088180288a22dcd0a025,
0x25992004000040200c040140601c082201902c220600a2288b734280942355558025871c87303eba,
0x140601c082200b088180288a22dcd0a02508d55025870340eabc7d1f1685d06214d7dc5c2003015,
0x40200c04
]

private def chunks_1 : List Nat := List.flatten [ch_1_0, ch_1_1, ch_1_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_1_ok :
    checkRef 4 10 1023 31 1459 60 0x6fe800000000000006fe80000000000000000000000000fffc000000018001000016079000060046dd62483b42100ff0f82100800000fface54987fdf0000346501dffff0000a86024c7f9f00000000000000000000000000000000171020202c20004060100c000224effef3efc007fffff6ffcc7ffd896bfe9cca0007ff000000000010006cfe9cca4007ffeff61c823ffd5bfffd7fffc00000df3dfff7c00000df1dffffc00000000100100000000000000000002080bc844f64107020a200407040080008fff5cfd7abf924e00000000000000000005a040000921f360da9db0019310000000000000004218004020020ffeafbbff8a6f892af55b0fffc00ffffffffffffffffffffffffffff88aa73b0002000ff
      ((Nat.shiftLeft 1 49, 0) :: (0, Nat.shiftLeft 1 48) :: F_0) chunks_1 = true := by
  decide +kernel

private def ch_2_0 : List Nat := [
0x1f6711fa0011c4748b7e46b4c4337e13f7e0003c0eb055f9000340cde077c0b7e000034113b9f7,
0x7ddf824d3e0c4334c5291ac1c3bceb031f0385e1469f11a08b7cde47d5fa2e8bc2a96c5c1d5285f8,
0x282e24cf05286b0c9397f0004fddf0ac0b781fc000280a433781410282e3c1391adfb0013c4f5de,
0x55177f8007ddfc7f48b5094024c29475df7e4141ade37f00046918031fd001fc0a0297ede050543,
0x22c2e37ce04d4180c868471184e4937c06b7c5e27cdf57e8ba2f0a82a96c7598d289f80013e77c93,
0x3a4ea779171a00a7e4157806b0a82b0a138510dc091fc001f87f0e93a80a7f8280a59a781405041c,
0x1a1e56e1ff70dc52b9ff000ba2f56e74cae7fc007ed3d4c4337ec000a0297ed4a504320b9397ec00,
0x555fb0014d539f821089545fc7dd1d7e46b7edff801444f42e7e000090360dce13700c800004a938,
0x628ca5b57725a04000b12c171630ca80c00725c42c602001444f42e804007a6007a93d7f00016c57,
0x81c002a18c32a055c56f29206000962e978668c581400808a8810b080d8c258ba32978668c580c00,
0x7f201090360dd40504e13702e04cda45c1221cee4f89381cb22c1602a20481c00819c960ca432961,
0x2a208028f13601703cba45c87810c4639883289d5be08000ee8181703d1721e043109c6220800134,
0x5c0f45c87710c46117f3289d586080000a3c41703d173688704816711183108b6117f7149d82400,
0x71209001f420df354df11adf03ae0a000c430d845fd6128209002010b8250d8370cd3c38608824ee,
0x7f412368d0000ed3b8b52d8fd475fd2a8db625732f493550d0334ce33d9934000765db340d000209,
0x720a824a82e8d0310c3639885bca0340005b5cc628c5260a0620a62956c1ad5322cd0028f12d918,
0x1586670d262704360cf03aca02c5635b0007e1eb7ee07341415103134000821384d42b0d13c4f52b,
0x7b8a058dd9154f03acb176400539ec225d94d1227f04345df976400301f16edf010ceb76400541c4,
0x28183154005fdc3154eb7c1f14d20132455001d95fdc328c55724f07e4892100a465d90009c7bd83,
0x557edc37bdee7b16c5809c718683bce910de96edea15400278a060d6c0016c7d1f3765601549e,
0x5f5f80009322589764002718c764433bcf03ac682c5555ec6625d7c25c006ecc03091f5054408dd9,
0x505bd0b8684e5e50ca07000a027d6d2e895765f810dbb47cc20a5417e0003bcf07e468475552e066,
0x31de7e000224844649e001fb538977e18c6289e224845b4ba81cf07e40a464970006510dbb47cc1,
0x3adf9029f07e0567ad507d1f37c534804367f14045c877e0005389e540664e201090360dd413842e,
0x7e46802955278667f09345d19031b922dd278ca91540050d3e0c4334ddfc001f819443499f8000f0,
0x1a1d6000ef3ade21a1b925cbc719c42c0d0001d4758b025c00340552a1f87ec97539cb10cef3c0eb,
0x7a4e93a868029bd464290551f07023375430607f471f80014f54080198d010d206f1ea0a5e96f4e9,
0x2956d5dd60259d7001c975cbc724007edec758797e0ef3c1f91a00a2795475800194436f92021dea,
0x10d267e0003c0eb7e40a7c09e465f1558874d080500360d5e20b144094db0311a724b12e0ac6318e,
0x53d5020056199e24e02d0dd315114309c3437c1847493809c92a2042c5d6000797d1d77cdd700065,
0xdd44818a2638ca81608001c47e8b17d5637ccab7c53f4d0ca6318e28a07001d67e0f03adf9029d7,
0x3adf9029f03b9d71a1545449e1ecd075c0075d4f201e281ca82f1d42c5702e99a821344ac2f75c00,
0x66a0982c2b0d1294a400505440da0b0012a4ac2f824005c56b270a0632080019a4ac3481c003bcf0,
0x54ed3b86855129835c42a0ba6296d280b65ad1d29dd9764002c60c2a0ba8220d0016357d6c83000,
0xa02f36d310c06b7841779e0e311c82a0ba63a082e129001c42a0ba6296d2da0e001fd7de0d0000a,
0x1fb4a47954951200683a4ed7dc0a468f103d290014f2020d3a4ea1a00a764ee4a5df4601c060df,
0x2d58482000821c5314a1611632d4a1000bd2f206660a231597820004711a21d400d4db0300f3b1d9,
0x1ad3882c2e095d97dcda36c160d4ee7814021d1905db0286082f4bc660b6316055bca1001c5580c5,
0x368db5bd1a460bd260172c8125b8fd2a9795cca6335db768b92e400334ce33d99334001e55254c80,
0x460cf001c42a1cc628b92e4003c4ee028ce001415113f0c4cd002044d1384d6091ac283141c2ea0e,
0x58d6f291b0000a8818ba2c8a25bd71638a466400028cf5b9350b82536998000340ace45b80004816,
0x316055bdd900199328c5585b00018460ca2664004d59a0b82536c35379996c18460ca237800328bf,
0x3f561720c42d5e7154002a0ba5bcfd050b54618e2d8fd001e73f4c42a9793f4006c0a8818a2638ca,
0xa228cb56091d24ca1000557b5d675d292854f2020d334ce2e5983782b765344e20930c6b070da,
0x4d129001354ba0b094fd00051149572ac00584ab5b0b6260a1621c81fc514711a5cc932c8a7608a1,
0x3a4797dc0b548ec2000f469610016171c9d5fc804a46d7eced3a5f702d1a3b00f4b8003f4c530e0b,
0x1f8488eb7c5f0758004b96c5fd614a5c51e4cd7d4ca7cd344e1f11adf03ad2e0006d1b9fb3b550,
0x440d480ec4642e051a5694007212e19c44541c17d1f37586d7ecef3a46b7a5207a8c27b17f7b52e,
0x50cec284a10006d1b9fb3b5503a40d225ba75c0019c4454157705f4224847cdd61b5fb3bdba3a46b,
0x69400260c55cdc529c841e5804b8007d9994b8a228d82695d73f52971484335f56c1f34d1f1311f0,
0x7586d7ecef3a5c3195e97b5207b1ea284004b9fb585c34b8003f52e5054482c314d12e0018460ca5,
0x671115073dc17d1f37586d7ecef3a4657a5207a8c27b1cb7b467000a1711607d16c7cda54b844,
0x1384c20b09561000a02749f5e1600006d1b9fb584ed540e90340b6e8875013c0b0294a99e0712e,
0x281c3480f02d1a3ac7f1ad3c54c8b2d8005054482c314d16c0016c4a5775b4964a4005bd782596c,
0x4b8fd5856c0ac342d9296398c289775b49619c002d98e630a52d800314ca261732a9a63d1e4684b6,
0x5120b3342908d384d4611882a3b55334c0a2107920c1202d162ac000ac2e4d4a1000552aca12a067,
0x61188ed54cc55093c1e47f835983f40022c836620d3140082ccd4e06254c7920d3c2d80028541,
0x8b3160d3b4db17c354dc343799a4b8ca330bf5c4c50018a604a84b800509404f0351fcdb83529,
0x511c3707f0dd432d8002acb63f5264e16110825338de3147920d3c2ac004a4c53140054553180de,
0x179f814d383bcf082c2e0945f029315503437ce0060350c9e1038da778b67f07f24d1c2ac0027889,
0x314cc830a82f17b5c0c7255885f4a0314004b9992a18e630c7314003320c2a5755f4a02d8002ac5d,
0x4a4004b9992a18e630a23f400480433bcf01a00a551fc37ce024c180c91c4747f0553d778dc039e1,
0x5c0955d57d280b6000641b9575b0004a5310d0272d8c5369e337a0d22cc50002e309393316b5d495,
0x534de7dc791edfd38000315294c5200d027330b6368e378c1020c87474de10cf00281538032370bc,
0x2108965cc86c4112e0ea320002da0c331394c42e2d800334fd3160c331394c42e3140018462174e9,
0x634cc03c114687f53884225976c4bd224003a8e92e06855084225976c4bd33000830a432dc818154,
0x320005c57d254b6000b65054482c234e59b320a8224cc281715f495224005ad75254cc000a7290cb,
0x1ed1fdec50dea32d315b400028b7279545385f7b4ef3b5ec10dea480cd000ea3a40a2dc6827954,
0x3053d19c002a18e630a52d8c87a4cd3c0f103c114696d5354e1808478501378c72a4434f56530565,
0x535ea7b5ec2240019cab7ed6c380c522565831a56118371cc87a4cd3c40f0451a2014d70c60784c7,
0x6f4293158e29cb86347f24d1c314002dcc83f53e2e093474c500045118ef2ac003c0ea1146c7a520,
0x14d1a9bd320c1719cd2a0c8001c3330c8000ac3154d72c6a735bd304c5001ed7b1ea7a4e91a154,
0x140007a8297a5bc3a4613200022520498c5321ed7b1ea7a4e91a1bd334c157ccc31400719cd2a0cd,
0x1a8ef3a46554ced1e47b035fd14000555bd14066544791ecc84781c08d9d701fd1ac620400d340f4,
0x170001705855458000c51414d539bb1ac6213c6a3d8f07e4eb6f40a2780c0a5fe1a4007b5ec14069,
0x1244d49961114463e05c000672ac581a45c1a9575346e1412614000555bd1b9261414d6ec640a522,
0x10445118f80800000404014060881e080d7078001405c554491344e49961114463e05c0004a12d57,
0x35c1c0680000405018070641a06ce2064001244d139304981907c0000404014060841d07cd707400,
0x68078049546785e1040007023775c01e06c550f81b422001a84ec87084000a4314f5432041b000e2,
0x98c7360d91186c3d80f05d17348820a94508400739c82a0460006d179b748c761e02751845001dd,
0x1b45e3e1bc16829480210013b0a430480d11640c3d8220001b0893b084870d508028411155425143,
0x702370091221060893e6f09417954088000a430480db1640c6e422000212448841822071dd1dd54,
0x4250004422000cd57073231510844808867244884193b0a430480d11640c6e42100046700c719c00,
0x4f47d3140024488418ab001f0031f13d9f2121f3701f41c89056c222307b000db3441c1a40002c0c,
0x8c8e1f5c04104f1b00c3d8d000072244884293e238cc000290c031480591a47b314722acc800143,
0x4e8d47a80f7ad005346c35c00315c00b04f1b0f603c0e398d1000d01e88520d044200b340004ed3e,
0x301345c210000f05d1734400340d74ed064f8231fc8e34504340001e88520d04421e9034d10d823,
0x36c002a0aa634d7000c131dcb5fca834000084c8330d01c07350d3e55c3608c7a2144f1b0f6344d4,
0x21c8e4f8e2000701cd434f9c155c3608c7a21448350d13d8f716520340db2a0a959ce0001ca70cc2,
0x1434f83608c8742041098454e441000c8388f11f47a4f8f10010445c733815704c14120f73c400,
0x5506d178f86f05921d20794c1319d3104003c4cd570671cc8c06c4854441204944115421c5e6f0f1,
0x539ea7ac45000455385914cf3114001b45e7959e0d41c11445000cd570671cc8c06c485444120494,
0x36ca873dcb30845000c54e8233f40025045114007014d08deb4e9ea3d000115521d9dd6dc1c1b53a,
0x3d0fd02c487a8d47adec03cd07b8f7401c37bcf4000a82a567400001c10802cf412045704fd7a9eb,
0x7a441320e20513e1c07d4284522c140007a20c4550c3608cf41cce055c0c02c483dd190501400108,
0xf124084141c891220ab428410a430321201a459031b9050003313e6f15c24c8c5515117841000f1,
0x571421d02100021239421ecab08400570214f0912adb903021000812087c508222ac21001266f84a,
0x42d4b7c9f37d5fa2a0bc730c42c56964496104001c4725003c000290c0314846949c5915c211c472,
0x2885e0000a048e41140002c222b45919566780c40a121088006f54012887244ab6fd277c0930cdf1,
0x1956409628800525a7094ca2e948648771f0000b82b5247b000a72909a2c59342c771c4005a16a,
0x885e1c47b1a4321147c30ca232898280c838078445932a82100146644ba380002f0a678966164c8,
0x2308e500410008721540088000843c1048523890509bf244ab129f0495f17c9507cc8c7d5fa2a1cc,
0x6f44a10400085c0119570c4c40885e1cc8c105537105d08400509402385e000a8731861749654d89,
0x5087f4113c7a5ea7adec70dee7bc71001c01195754c313105d195c47d1f37c5f03ec0d410811e9bf,
0x22dc01195754d080c4c417465731f47cdf17c0fb035042047a6fdbd1287b000712448b1050810400,
0x4f1e90a5ea501eb535cb2488630186730ba7c8616a1f10c9f041c1103dba2514c0b82d3a04100091,
0x1ec001cc7255c41000211047b1cc7255c21001421c074501550c44a49c7b0010a104a81ed421fd04,
0x171c11286f489271845d1503608c7b1fd131f1033f8fa034850001305cd41f0004f0db2a1cf72cc2,
0x1fc7d42940554931290b48927028611743608cfe4ec7c1e51369c750d14c28000105421c07450155,
0x249134347c39cc75f8b8600a82a5871ec00705572813c1ec2e7adea7a50423955161fb1513416000,
0x1cb70ca828000128cd550c11b47b72dc32a07b001eb165ea409e94140a060df070273554c31875,
0x254a22e00a0351b40c7c32000688fe3580e2d51446c752dd922e000414fa4340a2dc75359922d4a2,
0x7ac5a7a9027a50502818688ca000a0304c2321ef609ee7b1ea7a5053e8b72b16a320002a16a62ca9,
0x4887b0013b2e98628cad649072bcd6001401ed2249c5d08cc8320001788e1ed2249c6117423284c8,
0x2e0aa5a4b80000a0351b40c7c320000acca42871410922a1e97a9eb538a03096a35886500c81ec63,
0x2e08e24086794d62f56a5e89d2e000500c108ccd62c4a2a495320fe1f11446c750554c34c260a8e3,
0x3342a129a22d0b7608a862ca9254a228800321822b0b45a4b4000a82a969320007a5ea7b1ee7bca8,
0x28cd3f8c131c1534c2a354c65f97a291802a187614951ec00280b8411053e85e2380a054c108cd3,
0x1788e19ccd12854488580002e0b12817a00410a20007b4a1231845d289eb151ea495e908d044148e,
0x244ab2210b055bc02861174fe1ec0055c67204cd6fc4a19c0050858250814f0a21ed4d7adea7a504,
0x174656f0874200b034fb05000244881ed0a4f8931ec0055c8c54c5d6f12221c4a4107a19dbd19c00,
0x843f18553488651b4f00ec00499241a02100061194eb07c0007c141303b084851607b55c6723153,
0x480e97b5e97b1ea16000770230ece221dbd4f9bc1505f568ef2045c0f43e4983b001b54288b4200a,
0x141531c0834f83b000610fdbc55c83199532140049858101571405b1c15a4f87a19c003bc590f95a,
0x3bc3d194ed54c8c20c8b55c5019ce916dbf1f48e1c10419c0002c0d460670003b1cc67214ef0f465,
0x2f8a85903b0003b0c41f498580841f000671843f118c4215f4829f307df17c01f001c4730a821400,
0x17046000610fc460edbc4891f1a0236f45e1c07a5613c411eb7a5ea0ec000c4c45005e1c1dc42871,
0xef6d46524c5e3b4230292742c591fd580ec007001f509be0ecef0f446771b508c5e07c001c074,
0x61160230c51f1600049c681b5fb55121228296f058001dc0ec61564862294008d271a06d5503b,
0x774d8098520013f0ac344f0d21fe0d288003a51e7a40b7a8d47b00f7b5ee450a07bcc12a0a962c67,
0x19dec071ed7b9ae281ef304a82a58b0ec0008c360c51f19c59168544d555544a2228795513c1482a,
0x481ed7b1ea7a4e917c635503b001426f83b1c0740f06f160ef194ed0285249dfb3a5217a4290b1ea,
0x7c000fcef0f43e4983d0003f101260fc000ec72244ab221b4429f0565f27c47b4f8e24989316558,
0x190af491392d8c1098cb400d738c3b0001c2e82349060590ad26d9e3b197144af28cb60ec0007c3b,
0x18164214ba259f421d8d7cdf17c0ec2bc116e91d1b99c2d8b70ec004f8e280083794bd0ed1f66c60,
0xa4c51403e000ef1ac6c499be165203a5e97a9ec7b5ee560a07bc721cca81185050c3b0c43330124,
0x980f2bc1138d012d91d35cb71440050c460fc7d314e2561047ade97a8400005c550940fc000c41b,
0x350d34e42a098df35ccb2d571148007a5ea7adec340a07b9ef400512244f028f74647c144004e59b,
0x1f052160c7588b732d9c144005fd842749f65858000a8148c7305881480040167404f72540a0544f,
0x1a06d0f84008c367711f1cc46141fc388831e8514785916c533c1c10291981c7c13cf60f80014517,
0x7e4f002840565bc214737c4c42c5507cc5b7d5fa2a18d6389627d6b13c0021c8346440001266f821,
0x1aceb7c04f119b45647f7d1587cdeb7c5221a06d0fdf93c08e45c0a7a4407a93c0f80050d426fc6d,
0xa4b04f1131fc4f0006a1a05f4986b3adf07c5f37d15953c700f06f248290c1131a40c100000f861,
0x4295424c400004013d266f8211c8910a5b448059084001846b3adf07c5f37d159214721c03c1bccd,
0x2ac887c1594f9f17c814000211006817d220840010061489bc1b4862295410000499be1b472244cc,
0x6308c7414830c1f000982697107c000040200c040140601c080241e074190503d07c3b0f82150872,
0x6a4280ec0008443788bc0b5946a4bb08400754c34d94809021001dc6d01c2e8436b5862f0b06501f,
0xf800788972f03d0004a12de4578aa12589540b0230820843b070bb4e9940a0bc4d5e210c2100148,
0xe43a3e038001f27cd4f7d4901d5fa44ca80303e7701f070427741f000210f4435448c5404e1255e,
0x7c9f353df57e8a82f03d750b0650bb774420e42112c4910421001b41c87315439000050180705038,
0x3ec610f8007890a08487084000e478549561103d000721cc5c0e8001d476170390011343c0c7c1f1,
0x140007c9f17c0ab17143230330f4de174534e531090285204f0004211cf8100003c1a40dd3913502,
0x35caa31189154006bd486b0100a03b39080059567994f2781714800028184445100037091a46bc18,
0x845014452070d9044d20a1492090421c5a2a0636198925850000c43018818c00711c83105a000a8,
0x53dfa0e4a80849122c8050c331551102c4518d8662496084002aceb3cc5c50c481248c06c333ec3d,
0x1400053ceb3cc87125123ec0d13c0023c7e4550e22d120280b0343e0f8000e84f141f07c5f37d1f5,
0x7c9f07c43e001521447a53c5d14d394c4240a148144001414f21d0e4484f02c510005d14d3753460,
0x156548781753717c603bcf855c491480022c8c788374e462185573bc4d144000f85120c8b53d0f,
0x7e4f04640a1680054d5719852000370919f6900a465f91204955c51000511487e14153180624dc50,
0xdd1c4e466135f97dd170f8001695653c787d087145f34e5f1149f0130eb1440023c76145391484c,
0x310c92f92e5c56f2905000072244ab2201f7c1f107c0050c310cc3e1405120c8b2314f541e223c7e,
0x17c60151574c54d7b5ec7a9e93a4f2124500006218557134ed7dc0a33ce9670e41642879135155c8,
0x710c43017f144007c9f17c118140421116c11cf50280d33cf2390540a1354b424140000f84314137,
0x10c551385b7dd4d3a46b1a1371400079055710c46117f5805500042110471b8f57900a034cf154e4,
0x3845b0003e1ad374e44b0dc24338e13445a000431103e1440020c8b2305c1414f5408f1f91c1443e,
0x7cc597d0551440012d2f070244e0d9138596e8f204465000ec3445b4e0591b8f26e9f718c000dc24,
0xec0010847775b70708f7715112c550005c1455254c8f1f85a10847100f51ac0a194637c00b7c4e9,
0x1705123c7e1905a07c001cc3b0ec00100210f82100043549531d8821ac554dd3912c2416cce0ec0f,
0x422004e53809859774487702170dc52b833000a82e985740ae0840007d430c4331402110d5254c3b,
0x2815780dc0a850000580eccb0ec0016c360f80058cc9294b54e16245c59181ff0ec001cc7620904,
0x32cc75f050000ce3443e4e538098590eca8141f747451635886389f0ec0032cb52d851001173a9de,
0x992f14058168a80cc00140cb31d62140004e5370d85b000266812f2a45014000635886389f16800,
0x11c646e1b7028760ec1c090264a9383644e165ba3c8110cc006819e0483b000331707e0ec4b1205b,
0x4d174648002812548f03e4da124530b933140004e437091a43700a055190ec0010d5254c6b0cc42,
0x3c5a16ccb18ca958d622945a0017c5f4b218c00720d716c003e4da14c2a4cc5a002000dc3e788dc,
0x16c0012049104410000a3c0481244a54c4155cff4285a410d102c0e3985a0007a2003d525e66bc34,
0x421191cc3a1e8413c0153745832c63350512d56310400160d71600032cbe5c570298630015353453,
0x48163ec410003b098413e19f77530680680dcf64bc231f119048163511d3443d1e83b000504e05a,
0x1e83a171080f48202952174661044f141483696e0a9331040009026525a43902a1400002c4f13c00,
0x3ec5b07c00421191cc521884c7e4510000b421191cc15148f0130500010445c7314862131f913c00,
0xc040140601c080241e07419050200e14207d3e2208720d430cc400ec4113c501440a034f01344c,
0x3c3b105a80712f0a4fd13c000c0324dc41000dd3981c34d3a0b43b0015316d4d3ec560cc0000402,
0x44103f0330005042050000700e83a0000a02c0d3c04f1c8ab140001190a1fc331304812cff0fc0e,
0xf54e41454029df06c510713a69c280f40051da90a0510005021c8e24d060fc7f5385415ceb12c33,
0x7c5f2809d42f0520013b4fcbf0fc00429041fc3d000ab0cc3d429041fc3300087238934185c0fc7f,
0xacb14cdd11241b0001b1441c4e9a70a01b001e2724bc2c5d4160002047f42de2724b12b12e6183f,
0x5583906c000f48723893559540e452539051505702a022a0582445c06d3b4d01c2e9dd6a5ab6182d,
0xd82c0d532144005393c7adea1400002c0c4208e24d10558390cc000e8337c01b1400b0308e24d10,
0x2289253d5241c5d03dc20b02d0b8e80cc002389317956550391407f44db40380f12c4a3f1a617c54,
0x5c000b0290a9384d1e0174510013c5382c0a45415d3413c007a4331450a4207f0280d4f0503c04f,
0x330f48e24c5e559540e44f1fd0b44de26d00a12c4a144690c0354d1381505f134fa40817061a6,
0x541805f3bcf8128490cc5d4e0360d5320cc00060bc760a429c9a5e578650a50cc00729c529018,
0x128683bc580013c1fd1544de224dc95503315c4a1a0ef0cc00144690c0354d0570000c0380f3f051,
0x1001b05c70118740f06f0cc2c0a4584e134175524d4920a9e205c001615455493139123c00a16000,
0x1090f070886b83383018060002a0a92f58b2cd7a5d97e274330001a6b4300d41c34c7c030fa06c00,
0xcc000c4180d8354c8180013806018000310c1320c4000600c0380f39818000693e8e93c8131f04d,
0x1805f378542491544c930cc1b0602c0a93506000060742053c778ab03018001400f10b2ac0a04cfe,
0x2858118920f11315c2c06c00155b56d8931600015c2c1500054c924551324c3315c2c0a53406c00,
0x178001ac4b4e05a44113028921185c6d89416c00144545003a6cc3d028936d85a0001b1ac4b4e0ed,
0x2053a060001505a0f02242c0a7805e1241c0953a5048115000775a912481540490002d0a1ad4ec1c,
0x1801b001510e41806c4716d532491544c93144544e1344d4280bc575003c088ab115b3134495401c,
0x2c0d1ad3808842155301d824804180001b314370fa000685110460088002842c0b4e83941a14441,
0x280b160ec1180f24913090001c07d2413a3141c0f92c03c42120ce088000608e1c07d241080f553,
0x89080b02d0b80a02c0d068e83940f0c8d8070286d4ce11c1a0004b1212f0a0005443912c601a0ed,
0x1d49024951455131a0930cc360b0354c81a0006b068225444b1a0e906800238700f4220002423870,
0x70cae0c400128686d42f001510e44a1a0ed3a40b091532491544c9303c0e0cce60a4310900006953,
0xd9885d49908c00304ae5f19726436001745c8c10cc002e8236154a2b8bd63c23001dc08421001c5,
0x890854c0d1ac2f0c4a8084481382311c556e87605c0053939251e80d0274b52c680a908da82f433,
0x575ba1d81800001008030100501807020090781d064140803807c1710d520605906824238701f490,
0x770ce2e8af5bc210002609d44068000b02930538708185397c250844fcc26298e28c180004211c6e,
0x6021108471015d4bdb508c8d1d90c7080f0b82d3a0210001a195ba8046e4e0230014e4dc9406828,
0x8c00501a32182e3594c0c823000464288b1fc714f0a87a9eb534211886b130eb0840078ca9748ae,
0x53c24000742308d428714f14e248a811c40431e56d46b03cbd135d32b97a08c29304d62198b46ca9,
0xa4316dc42538846a93f070274ac23000471854e53c840c4006d4471854e6c884098006e95518486,
0x10c66174fb08c002047f47027000234f1eb7a8230003a2ac24000234708b2493c0904d0983c1bc2c,
0xedeb0a54d130284dc1a038000913c08c2d1d49245423001c20b02e0b43c500e82180f41c2d00023,
0x6800204791fd18084004f1ea0b5eb0e55d0680009c2311821428431108b140ff3c13c2500f039ea,
0xd0005002c0a4322a5146b80f070d40cc0061d8b30432001c37bc270002d240920e41a4544224c50,
0x2a40f0008e218237942f2f5d32b8af5e978358963018608c000cc8e1c09009831135b76e84223450,
0x1402c1d8407086b068000913c7a9eb7b1ee068272a0341d4771bc311410c1104003c6b08d4046c32,
0x22c8c4600b001ea7adec535ee09ca80688e0384b0bc60099b53ad3811c4306c0e0005c2308d50033,
0x3c000e88322c8c42906238930305c559131d40e00042110473d40d0000a02c0d0840f1180e4f083,
0x3c7d1fd131dc395580f0013c141ea24c94210777ad152494f7c9f14fc2e799c204431175ba3b44d,
0x534a806c621ac4c541f91991d7dc0c001e32a5872b5864b8ba0fda87704112c1b000811f45c06800,
0x771b217cba618c02713f5f12928d8e06c001302603c007c00c03c460693c141ea24c94211eb42871,
0xd02d03c001194d03de32a58706c4812c100a4414bda80700f0013f4ec2b070df0a01006010001b5,
0x2c0d0380c03c791fc1a4190f1bc0b0013c141ea24c94211eb7b1ee09ca803c77454332487041c11,
0x1b80c0002c0d469038007ec4a1a0e9030000040200c040140601c080241e07419050200e01f05de9,
0xf06f4551343c9304c0e0313803c294fd342845d040001a4570c0621845d4fcfe6600f0000c55155,
0x4e135136093b8ba2e5d12c40f0002580c49060001805f3f8130000e03d3803c002853f5042904400,
0xe01f05c0b088811e47f068100f50624df00310b0281503556550520e44344c1103d4104d5080818,
0x2c2203d3c0e88b0f53a24c1c42da90283903556040000040200c040140601c080241e0741905020,
0x1101353811000931dd0e0540014c565401300001008030100501807020090781d064140803807c17,
0x2c2203c10170150301122140038294e134174a14d42a04c0d0291604816394010015413c1300011,
0x7c1702c2203c011d08c23505500130280d004000040200c040140601c080241e07419050200e01f,
0x200c040140601c080781d0641408038
]

private def chunks_2 : List Nat := List.flatten [ch_2_0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_2_ok :
    checkRef 4 10 1023 31 591 57 0xda900000000000000da9000000000000000000000000017ff8000000000000000000000000001c0000c221300899dfe02000000001fc00400240080bc000040020007f2800000a5020073c80000000000000000000000000000000000020000000000000000000000002380a0d86ffb1797d921df6ce54c000009000abffe00000000000000868030907ff000d1fd31857ff0013a3bf7ff8000013f7be6ff800000096effff800000000000000000000000000000000000000000004000d00000000000000001f001508c50c009c000000000000000000000100000001e2018112300306200000000000000000000000000015245657c0000e1fffffffff40001ffffffffffffee5a6755fe2007ff1154e760004001ff
      ((Nat.shiftLeft 1 16, 0) :: (0, Nat.shiftLeft 1 49) :: (0, Nat.shiftLeft 1 48) :: F_0) chunks_2 = true := by
  decide +kernel

private def ch_3_0 : List Nat := [
0x5e1202581b1d40a691bc5a885b20001747a51ac7000421051f4a422064215e8756ec996a5b0242c6,
0xb1d7708d1f4862f10043b20586f17a240916cda4258820fd604800ab2000515468cc551cc2971584,
0x266cab30001181f61acb001a66a023284844896b05eca00090245c8690990fda8b24006e26eb1979,
0x619a708acd0012a8cc4417d77b34001e0775dd3d515508e859144585eacbb30271112ab3000b25be,
0xb39a72409171dbd258875aacf000410892961819b3800b34270a0195dd7a168751f13d8bdb915891,
0x1d879b3c0ab200009c444aad1000280fd2968c41b4000b3c536e49123da969c841056b4cc17b3c00,
0x265a26b490b34006a5b0242cc0026c22089b06c0af6bbb22cc5e6cd5e2d0b45771693d4fe2f5013e,
0x52d5690457b48dc3b1057a6d300297378d0842d200041089296b419b3c006ee6e1051f4a422066cc,
0x2095e57ca005da50f6411e9bdb488742968339d576cb7b4c00155d26f5cf2088714d5e57d6828017,
0x620537a61885d002d0bd7c5e9000ef3a8f17aad500218872172f6d4000ec429057a5e9002d3611c7,
0x5d5f5c080061a54ec3d7a4006f5b921d675a0184eed57a5a5282d43b10a339e77a9db2e1e90003d,
0x2308d225a222e1847d29b3de95fde90001e115ad86000065ad1163a4ced31713e7a45d1e85552d84,
0x162d3001780a8468cd2b0613e15c586fad3002d15dc721b8705e1e90a1291066e23089861e9002cd,
0x4f5455423a5dc991645814aca07c459dc3f24272b58006849123da2579675bc7db4c711c93d515be,
0x69ed81613d8bc6d08dbb6a499b6000516331b4296eda9266d8000450891fb5c001b0711c9ba9b5b8,
0x902466f6901cb64294a52a8cc450f45d145b3610971adbab64005dc6e9b9bbb5c996c2d900272,
0xb5978b66d80fc2a11a6d68d294aa331ac1fb69776946e265bb7a40008c438bd84160516f19d166da,
0x5c9123d6b6a484b4c0022089694996ec6d16877501bd05c8f2116bb2000b22beaf6bb7a6d322089,
0x2388f228a05a1a4b586fb1db6b4c00715cd14457b553eb500a370ce5a5db35ed60006d16877501b6,
0x33a0fb6800755dba00b8b64004fad5b50dc339d576e802e2d8002c76dad6002d39b9bbb5ecc21967,
0x5795f228a005edb1747a52edc001d26f4865a2d8170575fd44b6a80b64ef40ad4770c9b6c00330cd,
0x5e0360ec3c8e91f4a5335dc2a06ac8b4c8c236d61b46fb7480b715e6908a5e000695a922edd00080,
0x1d4601f1b9514551c5c3b4c001c85fb5a5b212c8000360ec3c8e9295dc710a85fb5add96c848e800,
0x6a0262191f5a25b145c31edf2330ceb6a0fa1ad4934c03c9e67c8009f4f93f0fd805f2774bc7c800,
0x799f20027e404f9771dd7f8c677000110274bede001b67c84409e334bc5105dc35407b7c800691b3,
0x2308d2015e57c8a282d35fdf21b0719b5b95155014417b79a821968770cc33ada83ed482e4d300f2,
0x9b88cb51ba22dbe1807c515c815adf0006c152d3332819f4fdb5000a2a863f6d3002c85dc380ea6e,
0x7217ec816ad68ce2f24420085a9b7c007cadf1c85fb5a332448d9b8370e11f6a4217c8005dc38,
0x1dd3d514591805170db7242e20008f21167b8400b51ba2288b5bdbe1807c516331c42051d20062e0,
0x94ddd750bc94c003c0de3195f94c8036a1b94c00330cea26e5002839f901b9000579671f6e3001b6,
0x1f48657da805ede7c8005a1b1b94809f95f3e5fe340dea25e677cbbb980009da821968b967e3e5fe,
0x5ae530003c0e1a68e8008e9f2b7d770e03ab82e1b886d1b13d515501646014ae32388a2826d94ee6,
0x9b9770009925e3a5dc7217ec751633518561ec79715c71689023a2f500219c9a71d4376e53321017,
0x5dc0017c5a8ce2f082df001776947217ec70d5458cd461587b1e5840666f674916a42147e2f1005a,
0xe1b25e82e5e0009aeb7adab3ac5e9af2bb5e1f22208994d770e26eb7dba1d4546f8907207b1653d,
0x94c00afac07c800b45a40b5214a8207a4000ac2c68db20006c1d4546f890245c81ed3d1666e0bc30,
0x1b4186ed75261780005817193ad80008029485800b45e68d451547794ccca1e8a40e6b002819fd03,
0x9f27f3d2c000285a1cf49ac006d088225ba5e1e92448f6f8749ad2a0c4430b52b68c23ad93d8c13e,
0x48e4c21d7523ec03326b14c55602df838f543d077d8f50020a3d4b67da1f430f5001033d20ab7c00,
0x842100010f379db7e1ea292e10015655c18b80006ec983d4578d2a41c087ad9bc430004f53e02818,
0x41d03381f61e980b86e100272b807a1e580b890f40df8b84da15d44b98008427c818f8b8800330ce,
0x2109f206808b6b840008d224308d279b5571665b87f21c17b9874ad93eb86109f206808b643000,
0x4317e9b88d279b5571665b87f21ee141d0f7d80a4f8578d1921c1f60012c940d907df61e453621f6,
0x5b972244165d90c0012b4310c0017e9b8292252a6d43110c2d24d2b9b5a47d9f60006e1e17994000,
0x1c979b1d0c001f60bc234852210c2d43093221b5430007a66d430299c580262c71747a1c14b51017,
0x6ec234842d7da6b221e99b4911d5bcb8400b026b3326b00056149457d8001c979b1d78001789410c,
0x10343cda80e0d332e9000842856bba0001c4775e6e7001e99b4842846c5ad7905c77542e60026e,
0x290a4002ea9f1dd768b6bb0005eacb48c0a5756d20c1654473ba6ea9f283768b6bac00330ce796ea,
0x68db16b8881f41f5752e028a40002348ae605c88706e86ceeb1b2ec40cde43ee980e4d3307d83614,
0xba26d68e4c08c0a4893e99c17164735419d1dca4001f6b9d3d5155016460b28294a83110c2d4aca4,
0x255b443000264936d1b22250c002bdaeed14309925c95b8650292716d4292212a7a43110c2d210a1,
0x5fe833e2e60023a6c893b8400260948e9e9001665716e1f817b79805f19d1d4339c90f0010c8e889,
0xb9a715f8931b85a1e0769b53f5007343ca4001f61c85f1eec7519471e6e57050f9f0925026d16875,
0x256e60009224c886d5f61c85f705461e50c000a40ac2caf03c0eabb431e9b8489256615995c1f87f,
0xbac005e1f61c85f0d0305154669c7b1e49071eeb001b57d87217dc151879ba4000aebcaed0c6c9a5,
0xbb09821d6a028164f94f15c701e546bb4006f5bb1e2ec0009925c95ba6eb6ee501e0340c1bd69c91,
0xb42e4d1a9bb6ee6d49821d66430001c85fb1d7a96875215b9bb80022491bb472b1d7a6e475bb400,
0x96aab98cc33688b2c00a0a83442e6000916f4774f54516458145810d2c9b2400b9abdaed0cbada5,
0x2cb5e6cb000340c1a7bac001dd3d5155016458146720b8340aacb5f5a44bae82840a05e6748873,
0x6d6716ec886cabdaeec9baecb1b53d514589c82e0aae65f5a43306b210a19300a99d4f14ccda2267,
0x9c82e5f5a4212e805d22084259324d059591cec9a0cf8750da365de802032aa4d000cc33688b2400,
0xb9d3d16e72b2ccca2e853e24d002839f0f8b2c009ba6b9ac00936e7715b86f074934004f54554058,
0xb9c000b8330d17db9c6c1d4734f5591663d0615d20ee59f0f8775d7304bf80ee7002eb934887066b,
0x936e722091bb9811d6ed6e24d0002e0d1a4bb80018075515b91deed001c19aee76046016e5a6fc7e,
0x26497256677da4daeebcaf4a40024d0ac2c6c97d698881b0750edc1604730a9514b80a0596d93400,
0x51458936d1686676d1ba7248baf800b8ca199c005f5810ba4d002bc9b2bdaf90c002c17c8a443270,
0x1f0006ca3a9b89cbada70cee7726d41817c51477b9c00b8e672188a281b3598a2b9c009b0711b13d,
0x274175407b1c5c3bbc002707cb8c862008a28166969656fca2161689cadab2eed001b47248c1f1c8,
0x9b6d41b07527c806daee6915f5fede1dc175407c002edbbdb41f08b1f00027ee3201a82295c57ede,
0xac2c1f2705f6e399c6c1d4a06dd810d2ee2289c705a81cc3b0a9514b80a0596d1f0000f03ab9c7c,
0x9c48d0f2d1685f6001f61f07217e6cb5ac75165b0ac2c1ec8570db71d57b5f05abae551fc7c002be,
0x12a4ac43062b64faf00002c0f17ebbc001b87670eed002d61babe0b03c5fae7002d1686be001b5,
0xadaf2001f6272e72349e9855c5b87fbb6ef9b2d1688700cdc12696fbc02a085804885d1e81752ef1,
0x2687f6a56f0b8330d1b0bc817bcd800a81f4ad2e0601653ef40005d1e94bbcc004d522060210953e,
0x9b1a21b8700d1a1236f5bc6f4bc400b2ccca2e853e2f50009b22c9cba6e90008d279b57055c5b89c,
0xbd0001d2f453c8a0596fbd0001b85a4f655bb47fbb4005f97b0a83b1d12e7040a2694f5bc16bd000,
0x6d56621da2bd6f5000340c17fbd8000ac2cbbd7e5eda50eee96a42a4b80abd1b7bd4702294f5bc16,
0x279665716e2147fbc5ad696f75f98008ef348817bc4000a81f4b931028434fab6bdc00bd9a12349e,
0x2095fbe2d976dd5bccd83ce013cc003c50aa4af8001b5706f16888221dbf96857bc4000b8330d1a1,
0x71ad3cc871f9bd57c5dbcd4405c165c4184f85cb968242900a2601340f3001680613e15c5c73ae5,
0x1ff818c1bc400330cd789de3d2ed002edbd26c1c2f5bc48d232be684340c03268add5f9344a88b,
0x9ba6bbd02f0c26c684702448f6896fbd45d15d804f82a0612b9ac00512ed9fcf4756f136cb37aef5,
0x171a45f93ea8c3b029374badc9ac003ce6b1b85a1e26c4f82b0b1b202ae9bada76002a0ed2e3cc00,
0x4c53b06adb061ad6205d5a14421ec9a090a3468483cebb6c000ac3b691374badcb700068a720ac2c,
0x3cee399ca0b5ae71b870715c123080229c7bba6bb6c300b1a13cc005f97f1713ea8c0ab71a186032,
0xb8e67282d66f66f1c08628c300caf6749689b97e170804faa3b600a4aa4c0aedb00051155459ac00,
0x2349e21566bd0006f48728d686c0184f94f15c5cbe2d9330cd840ce82df82fed90002bbbda5b7000,
0x9b070b6491216f46d64b9b8a30bc306b58006ad9002e7bb9bd9bc870c032bda4b5f93406ad9b6400,
0xbc81805d4f5b8162892e6b41fb0000980cd8260d3d2db001a508c43bdeb66b4f5288f5002e9b6edc,
0x99af20613e53c5cb6e7f360f435dfa754dbbc4f5000cc338cd7e8df3620eb6c00b00ccb6c9a5be66,
0x14d2a4acf52349e5716e1fdadb881f4b80a4f94f55857368d97bdf82c8b20026e6edbc3d6c02296f,
0x268f5aac5cb2ccc3360f824bb298b77dcb2002e2b68d99f1db3e2f13d4006882e0cc34685805f02a,
0x6dd3f16cf5000b20ac2cbbedc9b97e5eda90a83b14c330d12e9bc0a2349e4f94f5595c5b8161fd6f,
0x43c76002d93d4b299ee79bc340c032bada25f8800ac3b57d7b4ec53904174dc0a0594f2c8001c079,
0x13d514582c8003ce6b2c86e16a6cb593d4fd400ac2c99c761e4539b57cba434bada92349e0f03a,
0x6d9db0026f6926b229c175400bae6f6866b6c9c122956002706d1be2c86d1de6c6d83c23580bacf3,
0x71c5c4f8185a086a08e13f8d18327c001a17542b754003cee399ca076cb29c82e0d1d57dc001b477,
0xed7b4c53b4967c6f486b01c19805305a414dc17558002288e74968172d8b00009ac5e7054423ac9,
0xb466e5bc33bc02a6026b17af55580055a70bbebe55800b8ca05588057dd50d0300caf66897e0aeef,
0xb686b000741adb71ac00689a10d1d5002706f8f3bbcb29b06f3cc007dd5699e706d1bebbc8d23da2,
0x56643060730008b271b53cc00558f3b8e67281d50ac2c1ae6d5ec8a76db52ca6121a72b2ca259568,
0x1d00099c916d073002ee1cddb1be6c0ac2c9b57f1d06f000b2606be0f02b9c66d6908728c730c968,
0x71d4417016b253e4dc185a086a08fe381fe750f76d0006f6c021d56001b57048728e6b96968162d8,
0x6043c7d827b788728e4c05c0a57e432005372053002efb717e5fee32803b4c5254ec74239569ac5e,
0x23a6b178809d9c75105cb253e0616821a8234688a10eb14c000ac2c6ca6d690326d1db4f5502c859,
0x5deb2ac4a4432bb1f0761acf31ceee1bc53686be0c0329c1814a9214d2e3280b2065db5f87455a6e,
0xbcc6b002f69bda11a02b0b1a45f97b5fc9c26c3b1842a5452e028169a05c000641a9bd6e49c16400,
0xd6715f88728c380dd6847d33b802205db357c821bc0022c9c681bb0f03b67d294cc800a95f60417,
0x47d2908821065816c2d6280616be6d0d4740003c0ec3647d299b42118581b58730026f1a06b69036,
0x47c740001c0fd7f60441b5ef34cdad05c8357c6f0006f1d09c1adbd1ac001ce715f88728c420dd67,
0x1706b9b1a1af8611d07622c9c67dbd6ec801be455717bb3c9d170009b5b91bc76002715f8a3106cf,
0x1b66e4613cc009b1a1af8611c97d606700a03eb8ca04a92906c419d992148a400066189b61f000,
0x54473000380dd8147d29085770015610841605290a156002d61c9670017f0a1290e41e6219214956,
0x6e89c1cc00b8ca02007322c9c915a80843b4a47300073691a80d48728db3aa96809ada481dc0606c,
0x190691a859181b66e47122c9c26d4a7480a20d5d29000170a459d569bc685de6e5fc739c03cb51a8,
0x6e89b715cd148730007c2905c1cd67bd9a10ac2c6926e5fc8b271a80f03b0aa704b8800295d17000,
0x290002709b9c63a5967015e5520e63b6a7da08fe290001ce6c96c5f9c2d48e9ba270730006118872,
0x99c91216f41cca49b061189b86ec9c170002926e0b03867ca4000651986296ca46ca4a67c270a580,
0x68459bd8740006f271b8bd1a1af8591d8741bc009c5bbbd1a1af8596f57d1bc6f002b2acc730005c,
0x2709b0ec610a9514b80a0596d1640099c91216f4290740026c184621c06f1d267bd1ba6ec9c1bc00,
0x3c0e17e1bc000ac2c5ec6b00064185b7170001706f1d07c1646bbd82b0b26f6917e5ed7f1a08b,
0x370ed7e290000a0196a6e328086229666b0a20d5d25f4f51d80099d9f6a48d9b83747d2908474,
0x6c206810bf6b40036cdf7edb0002f12f8df765ad0006b1bc742911f4a4219c8691aa6f6e5bd1d956,
0x601db001294a039750006b4cc335b46d4df325fa6b40083211305b5001b07ee0e844c66d0009f5ad,
0x3321033a0b3f5f7001f6bc5b5331b5000c9439017d1f6001a99c19f3d45a23c8d5016f6b5d40a02a,
0x3f681904006b9a782dad54940062b6480266b4005bc9a6ea6d1694005d7628a637de7d9f8f982c00,
0x338ee3f50d3b5e83b400845f5438ee311ea3b8009f6813f6600008d2795c5b87f05e637dd409f45a,
0xbada9906de3b40076c3c0e8389c58009ede4a52807a416b9a76b60b3d45b0594005d5406120980cc,
0x67c412317e86156002beb448d2796e05d2208023095923b80055865198621f1b799ced0ac2c5f034,
0x3b9566848d2799f5b82e05e6d48821096358e0165bc9ab26833e1fc368d9a21d833c55002f60a129,
0x76da155a6715455000340a0414a5db0017e5ec3f6b4005f1800fd560006a1a1bc6f8f5176f353455,
0x164006f86a1817c5282e0fc3e029204c823084169b92a5bc8d06c9a6b05900059170ed9b1a2189ad,
0x216f42709b92d659b82994da0330cdb7e0d1640016491216f42709b92d659b82a94da0330cdb7e0d,
0x17dba558001aced0e27067d67245560026e5fef41aa6f3b4009b061188721c6706eabeb445968891,
0x364fd761ff39cb6824d9001477de7d3f4f97f206764bc6b400558661887c5f0912142b0d9a096c9c,
0x2795c5b87f6b4621c8716e94a029204c82005a365bc9a6b0d9330cd83e092ee0c844fd55800a04da,
0x2289a6b2180008d279ac5709a1fd6f720161594a7600055a726a4691a8600f03a0e17c9bda70ac8d,
0x984009c9a91a46a180420e827b784469d3107a181887c906410006b649283d5ba761b61c54a0596f,
0x156906611ae6359e706e83c2708b6815600091bd19f9b84298c001887c216f496c5f9c1ba8e89c,
0x1d1671d0009846b98e7067d67246610003c0e26ebd1676e89c22da098c0018c614fd4615e70b5241,
0x1594a029204c821099d805a36aad6f7dc9a364d9001676f8691a8606da6f1c4288e6180796700270,
0x819d92f0d90006b1d03c0e8389b97b59c8d2795c5b87f3647217ec76ddad1a474001be6e869181c8,
0x364005f19d6b4262891f4800a0614a5bc56364cc33a86790fc3f4f93361faa89a364009f4fd3e5fc,
0x4a43b0e52064c266d8005f0360d520674266b4000d02b5f167000d90a2de4a593078266b12082c18,
0x528170780a4e17c06c5900018481320842605993528f515a60b4ccc760009c19f3d48f5bc186b428,
0x1d065198621f1b71814759db60f03a0e1d85bc8f680d93d45b6ea605009a331f76b2d3288565ba4f,
0xa2d0137e1e338a532568850863d4006824521821928d90026f3cc2822a4a680861d0001664155a61,
0x3c0e26e5ec8057cf55fc6a9bcf309c8a929a021956000741a8686dc7153559148d92288e770cc,
0x98a742ca6481f90287b990f5001565f4361da726f08057cf51d8001a46a9bcf3229a01d88692876,
0x1d06a1a1779b8803648b239dc330f56cda8098864816806151564711d0000a1297501e336da6be0f,
0xd5686cc18099201d8001ac763d4361d1563cc6a5fd771d0002289c681560017b5f4383d4000d835,
0x4a5d40e41e059af09a475a0cc3368683cfc42ca67e4760027d3e6013410e78de62fd68001a869086,
0x3b5a49b88a270806a15d0ec2a0292e170005de6e5fc8057c760ec2a4a476001563648e70c7b1d828,
0x106cf47c550003476c280fc3e9b9292001e918d90988e6bc740007418c641845c151511daf60ac2c,
0x10caec55166e399ca0b207c1726c686be184715f474605a21a8603cd4a2289c0295d200839b830,
0x1d0002708b6ec945995c1f85c00270b466f1a8666f97f5e8231851f485ba10c9c22c926b1a807c59,
0x220891d8661885a6e53f18c59002cd6e26e1cac61d8009bd789406ab1e721845c6e089251665707e,
0x1c24f600450a59d4a8433640022091235b89c8641f000198625e476001a967c911d00016474b459f,
0x1d2d11d87c3b49224da00a5294a81f10dac16400366725eaf4185b83b400190691a9b86e97925178,
0x3cc005e07c2107d9be451a823604ed0016592829069816b0641a4605f58b0f4564d14a0587c00059,
0xb44414a41a3cc7217d7a518641a479619cd1587d5295d028ed0007c6047d190691815d62c0a1594a,
0x8f54016c5897a5c55a7e358cf834d7409fa16000330cd339fa8350255800190615e90c001a0b5ced,
0x7cd7b002823c500769d931a1a86cc75a000221b819466188766e57ab4484ba09169c4147d3308817,
0x6d8005f5680f4601f13451ed711416061a74cd4a58c1715883501c716c7c000cc3360d824b82d4b7,
0x60d1371347620d7e8d8760003ad0481e1a2e0b57cdd8002917b1ee2f5b700060159ce528830295d,
0x78ce2a7a9d468ba000d7868c22e5d9341e338a9ea751a79800a6a98469e30021586e1c2dddc00259,
0x1f05a4fe305007905d331044569e3d619b6a0ad576083771e62e8d8765f32f87c0021a309d92e8d0,
0xc6408b869dfd3097d769006d800168798c140749b63acd020e843080028484ba165928196b17b,
0x295a20d03cc005957ba00ef30a1586cb8308006da033cc79309b7810c9308005f4f34010a7b8f3,
0x3b4c2000621f1bd1823451947065ac3087d5764502818529341583d5f45a1e5403cceba36843407c,
0x2ddf31f00021c851f9bd5746006147164001649925497161a030865198621d97ab447c160009b9bb,
0xba100169402e8d82e8005f56840000765d62f8ed0006051d4a060565758620ef8308007f6032d4f7,
0x4a93406459595665ec16261a61f0f1309bd3b4f7854ba9c1fc168c6501e3340e2a7a9d46859000a1,
0x1666e6e03024e6f5e57c6ec721c42d4853408d819c0602114a5941616400194621d97ab44300caeb,
0x4892110cc22e955028165b452000172ea662e80094cccb7e8730800286ca6cc2920d2b574182e800,
0x5707e9c9a91aad15f02d4852a08059000591a8661a2f65fe725e9b80bc5c1c87124e4d5654d08c52,
0x7d8de844580010c16052220896e0661d9b9bac911480016452248966e15c1d882bac520009525166,
0x23da68d098265756e8161685f5c93f8c1401e4268f4589f90181a042fcde75858000cc334ce6d1fa,
0x6a0872616a028164c858002d10d1dbb427069899164006e26d19466188760b83f0f9b976c284a091,
0xa8469292b1f818575000008726166170002208916063190615193f54457164766f091bb9a40fc3e,
0x7711a00270308c20002a4ac1857483b6a7f3d1fd441dd75cbf430002147e6a15d0a8184ad01001a0,
0x574e15a000330cda1e093d17a0027f40cf4775fd36cb3771680001857483b6a7f40cf4775fd36cb3,
0x6a0c2ba17a9fcf47f5685fc18574836ccdb2cddc40000775d72fdb3001354d8175fc005a10320ddd,
0x15d00b443476c28074599c24a2487d6ba4509459000765e66e6f051171000b83340566259650590c,
0x68093265b867c76b450c0003f0aa6d4aa4a4a49207dac094439159f1f50000063190618f1464fd51,
0x24e6e6ec6a1a1786f24d08d21488434a9015951a05a3f1ed4d554512e8c214400545591c52a00100,
0x4d5221ec251ec005e6c72e800b69af5b41f0292e1ec001906a5f059000594302e0d0339b4765f092,
0x8c17488510003f40059185be5e6c72e8000b8340cc76165be5e0ba1866d5f09224ef39c4170aae6,
0x840ce3c0fd7b052002bdaec5216051254945b9665707e1fc7b67ed11d8ba68093365be5e1805faf3,
0x9c852194661885a6013f5005f18d479b6e4840ce3f4de7cc52000a41c85f5186718c7951e6db9192,
0x3e476000de3420a844bc19c00648204800a9954815817b95889127e39cf9780d7788da30e1116000,
0x51c76339f37d0f914800148641a46a1658018072519471e4581694019c76840ce3f5f3148009f9d6,
0x66b1dbb1c85800093260991715c93d6e67c370ec391487f9b9a3194661885a6013f5005f18c67,
0x6823a0d83b165296042a1ec00149a00f0360ed9f165292542a9c8589bd7c214a118c619753f15c52,
0x1ec0067de90f166571a01f8936f9ba1907b000521ed9f7a43c5995c6807e24dbe6e8641480026495,
0x6ec5f51879735c51f45657640028ba00063185464fc57290001ec99255a08e8360ed7d4a4640a181,
0x34056000621c9bb364002e8651693f5007905ee8bb1d217c835740a528563ccfb3ae847a0d030800,
0x1945a69d3f5007905ee8bb05f1587d5957ba01023be03811b7324560015d0294a158f33eceba11e8,
0x160621c86f14800b1d4015c5a519921e45800099254976823a160360ed1f4a5330a01a6b0d92e8c2,
0xbd13b594165ed37a08ed378d03de0a1bc007a43c0e90f158001487b2905667c427a43a09ede5b817,
0x6b8c24dc0a0596d15800159a91bc5f51c7b5715d250186993b0ec560007e20dce1ec009c5bd0ec85,
0xa92e028165b46b000a41ae6d194661885a2489359d7c4fd400c879158958e9a669c3b4c5254ec1a,
0x9ede24893188179c5525006016e38b6a813f50d7585200099254978e9a69b97d0ec6218c6454581,
0x241c85aa6f1500a11243150001482b0b0561ae70b85e90f03a5995c5b87e1fdbe190691a8596e8f5,
0x4c85b675561da7e3bcd6a445400177605a36983f158009c1ba7a43c0e23a18c649b9be1946621c91,
0x4cc5600054264978e856190691a97d6e5b80d835212e8189a69c4371811f4a53351e5c0881702940,
0x1ac00601ad17c1851c690003776d1f6742216c008e9a66a43776d1f6742216400266e88e9a605c37,
0x144001a428750165c86b17c6f1d8cc335b47e9f629ca688069000de340df8446f0014764c1809920,
0x7c851af2bb14888225b2150a49b5b80d835194661885a6e53f5009123c7915859261751a47469c38,
0x471214614c0021ca3271cc73c47245c317052000010080301005018070200914eb41ceb1156c1,
0x875f42d4bb33a041a400a19e87cccc2c1ff194003f0f93f61f164000a2de1601715400260a270c54,
0x3390b35e041cc0005c67aa05a4fc4d6799d17c2651d2002a311a5e87ccb02b0ce81069000fc3e4fd,
0x781ec39876001a715469549401604a12c5a0819daa1c54800a061245d49a164737cde07b0a81a400,
0x388e44611989a2c4447b0015250058b944a12c5a0819d911884800a5207642cd7818da3c1ef1e400,
0x7a0ae2aca7388e446626a891e395158baa138dd41eca92e5e1a811b29c00a71158891e3962729c00,
0xa9c591e41719df329c550005717d3f6784d2e80051947136e56799d0990b425208180a3714a5205a,
0x8120028183714a52139ac05a415e82c2063c07ba711b8851e396271e400154ba5184d674264800a,
0x1e5d48d92f1681b7a2792c0ec81920380ae29ce2390e38991e3962e16400a711b8851e3962729c00,
0x1719ede7cd9e6750916479a9e360285a480a7164003f5fc808b4308007cde83b0a7000597cd09,
0xb78171540051947136e530859500581682708188911201d80a520d71e5fc818bb16400368f07bc79,
0x9a316d5b0164fd81a113306900065a18d016400a959f93d5c5b83a0e0691fdc324c55164572e940,
0x23c8a73cdf00089231c33640015c5f2e93f5004409ede1353175017079769d98a05972249c3231a7,
0x171be517d105380005194713418480250846b1ac000e8381a5a751947134181ad20080690008e,
0x7cd0942d058806f000fc3e4e07d22042ce0000596d4f96c0a534211838bf294007a9f42b0a5810a5,
0x5d4696a46b15c5f4fd401346f0943947c550005b2e8284a5d407816628268c4a524d7205c6f944e0,
0x4fe2f13425098216519317ca5001a03663a699a90dd1f4a4211bc001304e4fc690005215055364df,
0xa5cd633cd7788ed0006f154a4a94d9381a76a438380002944a12c5a8cdc6084281d51f6783938000,
0x3b0ed0004a12c5a51d448cdd2b94962096002920082dd0d584066ad9ec22aa0ed340d8a1cd800201,
0x4fe2f135d2258825800a4f85f5123305820b74356101906e7b6a13b21ced33ce63a61936000a2684,
0x22c91240a570c4a12e3374821258824816002853000556808b2449073c55002a53648b2449070cd8,
0x29022b30196a19e21c681754d7305014c000dc3967069000250e51f15400b1c531a4e0154a4a94d8,
0x28da01380001005018511404c139421300014c6e1c0721a51f4a4200859f6a474b748b240356519c,
0x4014061444f12c4d5084b0008225ca0578490005372048000050180714447120495344700090,
0xb794003c570006e1c84f67da5adc35ad594140000e8386704f0005dbcc0e03e5f21c85abd610284d,
0x6d264e02215c006819f30887a91cc080a46a87634a85a38e61c000abd9467887290df7319f15c38,
0x125c8122b1acc50b1dc3259625800a15c3a0d5a51400015c5f51ee503870adc91ad58463c19675a4,
0xac1c65d85ab490b812062b4de2fde81c0000e8390d59f6a5a509488229235bc0d15c00139c72089b,
0x7acda2ba429105a19de829400adcd9ad5946105f51d8f0400e065746748e23cdf71dc3b96ad1d496,
0x6498852076028d2499fcae5053c0d8388e446226451118ace000298ae8d80018463c7634a857f0e6,
0x8b5118e0e38ba28320aaa5119a82a1328a9001074e1250290952aa7466a2a811546ea1a2ca92a400,
0x38d198ba942a8ae000263805a500677cde83490b2b1fcae4ae2acd8388e446226478e54511d2a62b,
0x294001694019df37a0d2415092c0ac7f2b92b8ab360e2391188991e395144762b8b51146e38a76a0,
0x2949a29400b782703c582a40017d4651c1003ae55dade3099d294a4ad6b82a539952b02b99238020,
0x7e8d632000955401647f19cfd69e067f10b2d9f42b8001619219c5a194fd819fc2ecb67d065001c7,
0x316122b80024c9a711c1aa864b2465080ae16aa85207f02a4949c67320d2425fc848792b065001f4,
0x140a8c671fdf37d1a33e4d6000ce348c27f0ae16940a8c671fde82c0ac810ca00242aa0791fcad,
0x64867168e0338c229de8a8cb02b07f81058001f37d1fa2f4e000020328d616a425200a3212719cd6,
0x39765d4a519458290756118f080ca1d8c23f4cca2e0a790b63361f4e8fc0292548c1b1600035858,
0x2940069d0b810ad31629a891b1c000a8de81fcb02b20419400b1c706819f150382a59e2e99d51c10,
0x69e121fcc2000263b1a79507f42612308002947f69c7042d1781065318a90024942612a80b046ea2
]

private def ch_3_1 : List Nat := [
0x7b0a83580051d521800f67ade328000400e338d2b7ab97f19d360fd308a9466ac7410924dff42cb0,
0x181470400e5d058001a067dc215038ad4641aab83280e30ade3819e180d63f6ea7d5fc2d0c2001e0,
0xad594610721b071721c9238605280a035755bc98221e9949a506cc200058721c930ab73648ead594,
0x16000819fc2ecf7001c2650723d4001846213d9262071064205280a035275d80f19e42320ca002b7,
0x3d4611884f620721c5c8724a21806aab1d06494a3281e0800a035275d57603c9a90ac93dc792b8b7,
0x1936299d064ca0006213d88aa1c51c460078177414a9109a0597530800ac6b315c58309a067c38,
0x2f0bc000601299e502de05cfc00147338f73f4ca0990b48204028b7528a9a729846cf9001192a4a9,
0x62a78098fc48154060c2001a067ea52883a0e0641aa4f5716e1fda7308fc51cf9380d63f6ea819fc,
0x3086b1786f001a76a4383f4000e8556a4f9000c20e05b6a4c2001a71ac606519e190284a5d407816,
0x12053724bc2388c3e4fd1bcc21906a1885b670601c4ca528260292012000650b21c4c20006f28975,
0x6989921a67b8ca09ea766c41916c002549fb8ca09ea760781907531160002549db8dc72805300058,
0x715a68e8661dc6e0dd952f0001605b0e0371bee325dc51886e1b5950e000281c77148e189c11bc00,
0x95c79508c0455c3f4002f09527c8014ee357ca071c8c7055c1a8621a00f045572f0001bee325c99,
0x1d8fa3ee047e9f02c4b1000bc0e03a0e4fd1bee325dc51886e1b5950e0002549f20053b8d5f924a0,
0x60b1000192c5a8662e81d4d7abe03370b1002b09e4196a2e8159525004a512c92c4d7376042f000,
0x12860501d303ee82f0004a51f4cc55088bc2c44a1814074c562c40051147b24b162c5a500175d173,
0x9e58b1905aa9d40028175cc55001a86605618d405184a158003715203c115d100000100397437000,
0x154a1281c7239a02648696c4a500593ccfb15400b8c97265c5681a6221004a51f4cc552c42215819,
0x265c569a3a198770dd95154000e8390d455b1c56b8c97714661dd950d400281c77148e199c115800,
0x96c35000351545b0dcb1284a09ea760641d4c435002e3400974a51f9d8190899d2c400b1c56b8c97,
0x85837000140555807800094266281d0001e0641d4c419002bcaec50120380d495200d9955a012886,
0x7284a53038b0dfe34289820ec0dc00330cda25e2778b70e0000dcccb94ed97c4a0dc00b0dfe418ef,
0x53d440284a584ed330d0b0dfe0dc0004838586c37f8d0a26083b0480000b03161045390f52c0dc87,
0xafec20dc556105009037000621a989154006146ebcc5d1200c51050001cf1b061650246146e0dc48,
0x7088c40400bcc5d03233a9428235a116c002549f201a1066746ac1d6884e71e77124a026c22aeebd,
0xbd1a1065abb3c1d6245b001011baf31745b0323368aa513af422dc76848206427b31ab14050001c8,
0x689c9bcc7217413031056848d2796e140000642876c1d8dd9c4803d02a3541400139c772082bcc0c,
0x50365a01505b41878bcc50001c8708a31a9c94180004c0c5b85b002bfb06c2140621a8681845b,
0x24dc31fdc05884a2694b521c118d0f00172580140787f531c817d0d0016e570140787f531c817d0c,
0x4600010ade454001387f2748c6895c16d9f02d4812aa395c2508c7167114000d96805416d0c02d0d,
0x75db0a1206712f8d80a0f44a8c50c0019f43115279a14300002eb1522b312ab5add9f4558e67824,
0x8c6351290c0008d685cf0648b6881d76c284819c0283e8c63512918001184308d685cf0651522da9,
0x585713b6e5342c37f91400061451c81c90c04c0c461a067d6e279a173c4209c9c671a20903e4800a,
0x2a52308d71da1066774684a4f9140551400233510286889b209ab1211a0018c4f81d029a226c82,
0x452443800066736ac8d209fe689ff4390e000240959f1d1a2b75a126c820f41958677044224e51a,
0x6511402c0c0790e1fc9d23162435c12681e001c74698c1294c0e2c3439a12349e6810d271a25d83e,
0x231a25896067c9a455c1189c4701971904a099490417605015aa92610d0c0010fafec1b090c40472,
0x902208130050125c81e0015c5800b438004347f2748c5705b02d0c43000721c31b90d0004e1fc9d,
0x3f0001e05a1ba30090202ea3414000aeebd1401e432c122494afda067c5b24d1565d0e1fdc81698d,
0x65dc957160192b1035d0acd76ad6b83f18d4884a19d47380d2294ceae519360a500024088203f234,
0x101922b8711c86c740ae001472b8767e8bd368cd808ae000d2339fc2b8ae00050721c24184e1fc62,
0x5e434884308d9c2b8002b82408c206799d64826182b02b8006aaa3925214884a10c6703d9e3294c,
0x348f7848792b10c002c7bcc720380f4d52208824670fc0004e1fd5c5800a035762b9061eac7bcc72,
0x2d91400249430857306343d0934a127f28e2ad0c00289a48e643c0019d0c1d9fa2f4da8090c00109,
0x3c1fa2dcc57aeb518eb8522b9360e2390e31ee269aa94478e5444cf8ba2a3111ba7c79001fc81a02,
0x485221e576208876aa497310f4246334a127f28e2ac7900079209aa06d0c6907900067450da1e507,
0x620204852006c0aa9cab002b13f2b31e4790002410d211ec006799d1c85f51d468d00e042e50814c,
0x224946819f24ed1294ae71dc81ec79a956e93ca42aec7bcc7205d9c488231e4006799d1c85f10234,
0x2ac00b447baf88d680ab4185dbcca53baf4688a50019e674727204e1fda2918262ac00418fc29400,
0x6949a36800044109a4c50007a176f32b80e03d702b8002ad9c6683db742841633184ae00041b3d1f,
0x304c07e0c1001fe820d03b800304c07c4e5002b1aceb5610c5368254d2dd0f4e300246484820f56f,
0x61712d202804de2f8003fcb42f9f12d00005d7135cc1808ff2f9f830400a5e89340f0000d73b0ee,
0x9198c2084a68a330a0a50002568add26c820f55f4d0f03b0be5104a3b68d340fc00038058ee30538,
0x488110dc000dc1e1e6a62946e18901078002959fadc8c235c7721a11c8199dcae38cab4619c184fc,
0x48c28490115d08e6819f288435d92605479000281052c0a000a987b1b46e1899f9e1c9238192c96f,
0x340fc00066188649d154064186617610054698e30005a1ba2f8c5c4190ae001a05b8a22940002c0c,
0x1b47712a748cd440652465c40698a25d418550753f10942e20298b97fe063943700076350d57e9b4,
0x19877724b23fc0008426075930659d1745e724e3000250f8371e52047c0a054a5238ae724e32ca2f,
0x192a69d015065546741810176698544140061194308191d460a99975241510018699762890500078,
0x1886c725c21808e5280d02d6f41c009d184189060012047c0a3fd051686e6367406505001c941462,
0x4181941d9e650660dc0041ea67100b1d460524dc0408e680a25d814056aa4989a06ea741c001b46e,
0x3172454140559d67a444e81119c4008a546344a1694e724753810b33a0481903414006883738d05,
0x6759e141c91d460741478d010081766352219ce0338d23deb93611746470101039520442c700000b,
0x1285a725c21d48e524dc140000982269cd8001002399f708501400019ab5adeb86819f28893416d1,
0x29a65cc0f49d35088500007061194064501e077725c2178752394a3700b51c500019d1400b3618d,
0x18abf70abd222bb1eda96943e1c0001406d1b862afcf572584652bd238881d460066bb371d052898,
0x100112609661997490787245e53ac93850380a8a39ce10020480ce13840067da92203e695050006e,
0x1084065c98002b1acc501c105090431ed264940b03015454e1680a224d721400023888372515d172,
0x546b001973612047d8d02840129a669ca25c9750546b1ac00414241ed2047c0a054a522172261a6,
0x42cf7810bf2dca9a729846c6b00115b445b38400238881ac1962a7636096481835d40a128185c947,
0x724c20dc002606b6819f296a528a4f38597360404818d69c0a0544a1692251d467246718ce0528ce,
0xcc33e02800ad318bf7a098000500658660cd81ac0065d8d360500004e0dec1140ff1ac6e18870,
0x1000faa0a9000199d58610422924a50003771dc843496248781686e1ac82a8d60260ed6199706437,
0x2b45239c123dc6418d9b148005114f17cf700134290165114f17ce70000b03c0e548ad0012092527,
0x70c9658960028a514ac71e85d4380b0494423d321a9a40f83d65852001972a422099a668ea89d41b,
0x2945c000df9ed9e0983d39c26000912159f92a45080a9002af4824321ea472c20185a56503d29400,
0x1712002960259a16ac1917000170199d6770885c001a1691a8b0496172bf58960af40aaec261e85d,
0xaa074000a5678a90280b4987b0f5a52a40058096686462140c5a4a9000199d5ab10496924a5000a9,
0x8c5c00024095a9148001389b209c8148721704d2a474066759dc22134006782409474ab67b03c22,
0x722c1688790f874001211ec3d694a9000f56506c1c871721d05288e2580b0356f1d000148e369da9,
0x688dc3d5941b14902c0d5bc740003e3d5221ecda044f50000c1e6f3720f5000742a6bb032bdbcebf,
0x1ec11414da3fc006759e1b0601c8717214a0280d49c0faa174100dfab1a0288f50006a178742489a,
0xafec1b09a26843e491231e411101c85d2ab1c89a23ee569514b0d037fe00a1cc4420d07ec7400122,
0x65c6a17af3531c87081423974045240f9a2258925c8f50012548c3d1e4001d0f53febb02c0caf6a8,
0x19ce042cce8120640d0c0000b030ff1419e12875521070006a17994520753fc003fc0b032a81e440,
0x5c8f5000743d507a99228c09603c1112aa85d17651d0c1aaf3721c22387400197678401d65437d9f,
0x510c21d549060f5051761510ca1ccc346034440035cd31d90c002048020331107002a64889624817,
0x880a62e6067fce5140004459d678401d46069aa85254a06071150f55d8153d4001a85e3fd846518f,
0x7c4b9000d534cd47e0a60005065c4a101a669e751503e5d972490182489a539491d4648ccfc42d09,
0x610c5da87150cc34603140002e4d5351f17e0b52e400258925c8bb001a29d2861d8cc345ff420bb,
0x7e0b5424007fe0c330fc001083c9eb7c1ef2dce5000751c54a2e400142741a85e512332e47552548,
0xb94246a18598525488d4401cc1869a755d8a2b9689b0ce67fdf04210b001448cce53f0d5351f1,
0x19233394fc450cca1e112fd1800204818bf45000aec15af4bbafda2b083e42d0b0004a1786063911,
0x47eb7ac6b3ad5841e50502c0d36837000744811f028f5445180550b2ec50140001eda9414da06149,
0x6984065c6a1ea3b108002e5091a861525981cc4043da628842000377144d7185c140199d4421059f,
0x1dd4513400715c625ca0205a2b8d620943ea8ca5921ab129a110ee82100c04e5da912047c0a10854,
0x1400b030790a2e8684500012047c0a054ae1346d189501400071274065a1284845b0546984065c6a,
0x1d1a82125d970635147765cd8100791d000b38411e4740000b03169ba1741f56104473001a20943e,
0x97816ac0756647a1686e1acae002bbaf450b049925ebf681a671c8e220731d00a049639787d14000,
0x1b46251474002a626497681a671c8e220741d00002920360256889925da0abdc723a5258c3d1f65d,
0x1d0aea994726497371a071c8e140001b86f1b462616e337195064996a1a6ba04003d352b8002b874,
0xaec0baf541afc6cb058c688253d4001ecae3d4001ac56178dc71099680881ce308f4d81d0001407b,
0x8d9d47c403d4001ac661dd3d1400010850128f54246b198774f4420006d1893d424001d06d188f5,
0x674b11004d001a21351f4a4211340026497681a671eaa9d88e22012050196a0849765c18d508ec77,
0x1404a1684d264973d5a0699c7aaa7651d468d08e222c9065076a2e8210d71d8bf794e66dc6351477,
0x2808168ae39d162700191504a6a1a658ee82100a976a40851f1019d1a1941d54943287a40e610000,
0x12840001c571897204c26886a1344a182a36781d0644d000ca361202940a678b913400135c571897,
0x1358f5394a0480a034ae5d02003d2713400128605040b036e32b95b266ca134001004d1b46242545,
0x2c506684192c400264976a276064b100147a98dc26497681c7238ae0006f1b86d188dc611940646c,
0x10840135c571897280dcb8c0b032e85d2663fda10455306463610400004d2c6e8030ae1287413400,
0x35e8985ce62b800a1e0033cab002759dc221d000064ab9d44d002e85ada12181969a776ac2210800,
0x1895007800135a12109192a45a94617304a958742baab3b4cc398cfb0cab85e8c2b04d002e5b0cab,
0x540130006d189095144a0d4000d41e0dc40139c725ca02049b125c3aeebdafec21080c04c4d1b86d,
0x4c9904c000c02f65c40000661dd454f44a0dc00a9a74065a1ba0a1210135b0546982f65c7819877,
0x58867096f22813000406985404c420cda728c87271c77216a2085aa8c983b4130018665c1910800,
0x3e0db7ac39000350dc13af02b0b1b2aeda62709369eeb710336759809439190754458e1e54496c5a,
0x48d241a4171d4b98fc54988180e5260e4001906a6604d00144059230e59d64c7aabad3398e93a220,
0x24c00a1ccc39a047bcdb13800af02b0b1b2aeda6aa275270932681969dc65bee30cc5c4444d51016,
0x2c40013893bb4f42b8752c514350f27ac93000763f0c936df12c4005223f430ae002a86710c1d549,
0xa18fc324b03a4f880de74313640cb93891746629449138947600299a6ccb45a232e4005d2f323dc2,
0x51231d84e24ce53f11434eedaa07600176151a6bb4b11d8752ba8781203398c47b476002af29876,
0xa1e03330a600286a3ce624c001d8a324085699c29684017476001c66885c2c82e0cd1165d9051012,
0xa99c39d01968476299c6688641a82e0cd981d80028c9b24083215a6575c00bc0a129696409334cd5,
0x5d44e3d103819df36ce67accb00012050bb3080069da30b8b9000330bda72c0001004269c332b800,
0x2f102ab1eac7176f3b9637430ab100007185c444ae1a9442c1902e6ed30921b1c1b721c26948e,
0x589605700a2408f722ee6a1a421c2d102a83504a1745f4f8df90c63100007325fa90e7b950c2acd4,
0x1d9a1ba08424cd3a1e90398760009b102a670da1298a60009725840100009d5860bccb0001932c82,
0x5cbb5d81613800bccb1138f440e0677cdb399eb1380032c19299c62b8b0179901d89210040002a6,
0x5895c0289023dc8690720b52690c261e826001c62c0b917111484a94881b67593135a469544bb44e,
0x2de07a30cf138003b0eda30cf24c00a269333c76001cb9686113800b049225c96afebdaec4e20960,
0xbb416048ab5be673d08f695fc40c760009b208912144e12aa36fc619580a574a31d893aaee52acac,
0x800c32a9f82980099c5c694a964c8fa1e00810e62d8c37ac93000f440e06808f230deb23c000294f,
0x512ed24ebbaf6bfb0ac33f0f82988f1d8002048491e4c084aa001a523d0364e02420c47c48f00287,
0x3462979d172ac0044913894aa002ab7208f29800a66c524c00388e4892264708f000b91d8aa17111,
0xb0ac3b10fc24ce2464a62a8ab64d087adf12ccaa000e53c99d7acdb2bd7528aaf7447aab90377ce9,
0x5d2bb048d3af523afcaab09a6b10a224eab7208f23c003f1142b00036deb7c4b32ac00aec14af6bf,
0x2b0f82ad6f5d6bbaf6bfb0ac3b1093298a2abe033448f0008f330cd791de2dc8f000ac3e0ab5bd75,
0xa925d0849392093000d3b0e87330a6000fc3e0e53c99d7ae161e8e831ddf24c00171115108fa1ccc,
0x1d800064266844e718b06882e134b21c4762688f206e899c84aeebdafec229893179116782509800,
0x6a013001c61dac124897afc5caf4a9aec76001a20b81d135116acb2510811c6ed2b0f8421eb7c4b3,
0x1a16902b100001fc9d2315c0e400224945995c1f8260001371439100269d4300be7762876138a3,
0x1f8f75100a129613b4f0340eca347e0007eaec48af6c2afc7e0015f4d0f02f8ec1f8000ac4f69476,
0xb088f120611a9cf1000012144120001285e960ed3c0d03b28d23c00720726687a73c611d9ab091a5,
0x721a91c84f13c00282e31f800bd02626c8270eee0d440064300ca77625881f8a012648aeebcaf6bf,
0xaed9c268525bc79060165623253c4a1844d64493a268b37469000cf399ee7b4d724c0068abcaec7e,
0x4886705ef36787b368933e0ab19c003f2f1819fb3009300198646f30845b05d2208400af02c1a476,
0x27c7e756bbaf021001c81c8696848d2796e24c211285d6382100021185440506708400148e324c00,
0xb076aeda517c720e947b1d9232827080330c526028184913905c27001c313c340b8339deabb9421,
0x488210005238d9d6a45d08c2064834000330bc316a42e148206719217c2f00126484150b800af02b,
0xc5474e52606027000420b83109c000849522494249c85b8270be77064340b81b69443676f316c17,
0x16827148e36a4230802e16c1750013001154bd9d0c42e00027af02b0b2bb695400e8174559d2e833,
0x78000040200c040140601c08024511304712c1eacab104c3971c40084350dcd970c95250927216e,
0x3b427002bc0aebb696dd5009c26dc77067620ca45740a0614917c1e340d129e963ec2100288a10eb,
0xa41a6a678168219d02609dc79d88328c900795d330d17f6032e0b529c210009b208965716024098,
0x8d00a0348712a598f8600ac002408b71dc8434822585a1b889580ed26027002b20c6b14c53b0d437,
0xb89b0ada1418850724b9300b09c002582bab06d0ac0071e7a2164e6c49d0b80026c822590e5824e,
0x360526a43c081a24a53125089ab2541b40d040114b95a5481b309ac06c0009d9f0f020091294c444,
0x9c001485c38da96283c07c196899d25077ab02100046114220841b1e066721c24049069c1b00027,
0x70483acab1574390292e0698a9e05a2901e660cc3447c06c001b862721c22402b00078199c870890,
0x6742f0003c0d9a526c8b71dc567c39acab10840006c2109c2b10abc0f0360eebb6949c26c8b71d9f,
0xbd9f26c82ac9a5ac41c57277274969d44e0c1a10bc006299d06433001c77149d0e6b1ac99f090e1,
0x314261d46423da1510160e1613c0ec3b8b480602318ef301ef0e80010833094240beccb741c0bc00,
0x70190b89b68da42149e93840000902448b71dcf2083a6201c065a40e800092dd0f41c4c53b1d189,
0xac831ac5314ec1a626750e6f4099c770c9b209cf23c615125a0583821d613c10a3d9fd0bc006201a,
0x9e1899d47a176f31a839bd2a9705449689a2081621d6157417061710e8000bc46114220e8400919f,
0x68400003a08024649316204a1745e0c41c709294b8680340b0292a50c3a0019fac831ac5314ec1a,
0x4ed9b9d46a364891c84f510160e16116e89342017f8b40e0003b0c13b85b0000d03d6113c0062192,
0x289c26d5d71dc51fc3d002ccb741c0e800118450883a2409122dc7720821e85dbcc40092dd0f41c,
0x574680340b4a82f000250903a67eb2ac43d9dd8620c39572757144e258306843a0001f0681c4b9a5,
0x951314b816035280e4317203406c000842f0e03a6281f0681c64d2e1285d1780a7208328c90965bf,
0x2489a1345e510160496f0bc000cd931745e724200001b0bc52170e36a43c08c20689882501f07019,
0x71dc82489a70c721854f058125bc340002f0e5c7720922685d70d911c86153c160496f0bc00715c6,
0xd08c7184d1d54f0bc00058125bc3a0019facab10bd980d039715c62489a135c23dc160496f0e000,
0x2c572a47b67d052296f0e00007c1a070194c5230282010da50e08a2203a0bc0d02d6f0bc000bd98,
0x37273238280003d67e736a87b1fc0c715c645492135a20f83d0008a2208c688dc0a83f4b43d0000d,
0x10000441087c5fb7e0b80f400ac6b20e0790ed860f4a9aec0caf6bfb05ab6887f0a83f718284b44d,
0x178f88cc3d000a9aeebdafec16882a0fea71346c101104203d7c45e3e23313c003f11433287844bf,
0xd83e6883e002eb1051f13c0053d4418040000790ec416184f249a21002a0fd104204d2c8710f5f1,
0x14ac1248120d9862a6bfaeebd04800135a51003c048a9048000f84d100120e88e26a736c8a914800,
0x48c0d95096251c5048009d9849e4961a8649500d0401154c280002f9dd8a0a039715c69d43d0284f,
0x13c001141f6283d0002f71dc520c9d9242f0009620a490bc0004846115a94943c10c316891f0a01c,
0x7167724896240a943826002b1ac8520bc4507e776a89015c00919ab02c1f0681c4b8520008220dc7,
0x84450c52508400328421e43b084000482113ea312857099ab06819a91a1214120002f0984507c3d,
0x18a308d04a0980013c270aea31285a7209028c21ac6b26a99f07c1a0703c48e3402c21002455740a,
0x7c7061826000206281a08000118456a5250f029110430a01c48c0d02e54488962500f71d74239c1,
0x9c466a5a20f026000200e03e1e43b07c5268a741fc2a1892d9ccdc23827002c1098200e1051e43c,
0xc80a660340a092221c1190a472412001c4134400e88e269c10a0001152547c3109c00ac6b20990d,
0x40200c040140601c08024511304712c1306c12084260d43709c2010abc0f0360ecf9aeda548d25,
0xe4281bc1b0009525c99714350dc42af0360eebb48d2547c0a0c9b2660887056d190630595105800,
0xd5c5058004951f0b43248c0a06ebbaf1a27542a27c84a904aa8c81714351401b0007e99ee371da4,
0x1f45f96c20001a20a8254a43364dd50dc5e27dc6080000ec1f6881d06c000581b0ec1f6ad8620081,
0x33a03838c90580006c20af03c0dabb1fa67b8dc723839704567146f7104d192eb6664f168a2701d3,
0xdc420cebc0f0360ec25aeda70b1294cc1a9e58b1694005ee874cf317c753eceb51d987a0d035902,
0x2549f201a2af2bb14d5f95011080000584609cd80e49571da21fabcaec16000160809525c9971435,
0x71c8e7042118866710331919916940164f33ec21001c5200fd57c5803c111a86855c2100046114d8,
0x371954ac290980010a3d158dc0980006c216882a0fc1d4b81902da199c1b002bc0f036aec7eb8e67,
0x51cf3704fb3ac4d7a0d03590233a03838c90ac0009abb02ebdafd860681c4b828000261bc621b86d,
0x948eac1c1134250001d62eb01e1002f08e645c11902c0002a069a762a7962c78169002f1402848e,
0x62c1b00028af03c0dabb0b4251886e1b595094000ad2e034250b019094001e0661dd950b4000cd00,
0x14825000621ba736098b2384a0a443a92481f4200002006ec125497265c571c250ec1f0f5860906e,
0x1b86d654200002571c2b7141f0a026b040b689230fc1f0001f0f5860801f00095200520ac0025c81,
0x17c7d50191978f30aac93eda70a204408c81941f000af7a0d6408c980c2800198134635442600062,
0x429fd0840007ebc0f0360ec21aed23254972640d715c70b433081002848e74dc10981962daa168a4,
0xad402e8281d371cbc1d48e51c210a0fe3ea033317ba22aa3ec2a000ce08421000e035828000d2,
0x2e029000560b4661dc29706392204a1ce300b000af036aed23036b095053151a70a856178dc51c2a,
0x2642c1ac4a1682902c7948e76070290023451d000a41a239aa9e5850847d190e0979b7b24f17f603,
0xb8c97058000942b689c5b0462082bf70443112bd22276aec1c489a403ee80a8000a8250ada271dc5,
0x140601c08024511304712c1304816ac6b206c1f11845494290aabc0f036aec2048c0d950531bdc5,
0x1541f002bc0f03baec20125c77149028c9527c9d7055fab00f0447174c6a1a15706c000040200c04,
0x26d625849d0448f4f14c05014001c7240a3275c1ab0551c5d30a40012453579c7ab08e28c71705d3,
0xada10641d0518a9dc2428c9d62d621b872281d3bcc0f0315f050001142207c0b03115081890a4a0,
0x949b02c0cba16b68561218194541158c1d0553c1144162ea81b811001c771490189c107c002549f,
0x79e51680b0001a0712e070009d1a10641b00097126bb032bcba274684190500006c141bc1f25c49,
0x342e8a568d3ac0c002bb02c0caf2e8109d311845071aa61e761906009149040214f0e005564378d0,
0xa8c0c034005194718c210a020001aa9d80c1285a5194762c63084e00a0fba21f02a00f001400780f,
0x2f40c000d0379e509400068198d02e1280c03c000f0360ec0f0641c034ad09ae8ab67a3ccfb0804a,
0x1140ca8daa1281a8d00b0002203e7661c24030bc1905a51c208d00e04021ba13c38025ab4ef7c1ee,
0xaf03b92562aeca057d4651dc11a063160f33eceb0a0ee3380b0001471dc5240a37046602c0d10846,
0x70c0c00001008030100501807020091444c11c4b04c120584fac6b20440b2549f365c070c1b1289d,
0x4000038e00a0253eead7c0ef03c003390a816037f4b8038005001e05ccc340d1ba2050340025439,
0xf0360ed234b937072760344a1694651d8b18c0f216e897ac9040d742a0303c00380286dcfb2a288,
0x129400780d340d14cce07f4f60400051e340613b040e06dca83c4eaa221341010000d742a0304000,
0x9c1c9d98709064041d3181478d0180393c380280345a096ad3bdf07b8bd03400214a1ba165b2410,
0x727661c241913c0614954c4a1801e340d1381ea3b00a0004971dc5240a30ddc15740a03c4211845,
0x481613c0b0300daeebc028977001b9d04a2141aa900a001c77149028c377055d1080a0544611427,
0x126bbaf1a1064a59d47408c410c09028d3357415030000040200c040140601c08024511304712c13,
0x74226248f12055185cf004000040200c040140601c08024511304712c120584f02c0a0d41f13897,
0x100501807020091444c11c4b0481613c0b028350309527c3971c4926ebbaf2bd686bf066c26ae77,
0x100803
]

private def chunks_3 : List Nat := List.flatten [ch_3_0, ch_3_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_3_ok :
    checkRef 4 10 1023 31 1104 52 0x6df5000000000000065f500000000000000000000000001fff80000000000000004000402000115560e006006b49fffe0a000000001fdfe4c4263377ec00004242402a73e000002466b6bf8e0000000000000000000000000000000088020500840400000000002901822295edc0fffffefddd39c57fcbfec68530807ffffe0000000000000040810000357ffeddfd29853fffff2f7adfff8000017fffff6f8000013f7bffff800000000000000000000000000000000000800100844000094000110844200001f79f9dffeff4f00000000000000000200000000000063e6c1a53100032620000000000000000400100000001b7d5ff7df46d61fffffffffc0001ffffffffbf7ffffffffffffff8011154e760004001ff
      ((0, Nat.shiftLeft 1 16) :: (0, Nat.shiftLeft 1 49) :: (0, Nat.shiftLeft 1 48) :: F_0) chunks_3 = true := by
  decide +kernel

private theorem refute_cube_0 (a : Nat → Bool)
    (hF : ∀ cl ∈ F_0, validCl a cl) : False :=
  (split_var 48 (fun hT_48_0 => checkRef_sound leaf_0_ok a hT_48_0) (fun hF_48_1 => (split_var 49 (fun hT_49_1 => checkRef_sound leaf_1_ok a hT_49_1) (fun hF_49_2 => (split_var 16 (fun hT_16_2 => checkRef_sound leaf_2_ok a hT_16_2) (fun hF_16_3 => checkRef_sound leaf_3_ok a hF_16_3) hF_49_2)) hF_48_1)) hF)

end R45Leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro a hF hC
  exact R45Leaf.refute_base_cube (F2 := R45Leaf.localBaseF) (C2 := R45Leaf.localCube) (by decide +kernel) (by decide +kernel) (R45Leaf.refute_cube_0 a) hF hC
